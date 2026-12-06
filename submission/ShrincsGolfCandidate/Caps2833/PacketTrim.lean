import ShrincsGolfCandidate.Caps2833.KeygenRodata
import ShrincsGolfCandidate.Caps2833.PacketLowSeven
import ShrincsGolfCandidate.Caps2833.KG.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.PacketModel
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.Caps2833.PacketArith

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.PacketTrim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev regs : List Reg := [.x15,.x18,.x19]

structure Scan (image : Image) (entry done : Word) (base : Word) : Prop where
  empty (s : MachineState) (p : s.pc=entry) (off : s.getReg .x18=0) :
    ∃ t, Steps image s 2 2 t ∧ t.pc=done ∧ t.getReg .x15=0 ∧ RegsPreserved regs s t ∧ ∀ a,t.getMem a=s.getMem a
  next (s : MachineState) (n : Nat) (size : n+1≤256) (p : s.pc=entry)
    (baseReg : s.getReg .x7=base) (off : s.getReg .x18=.ofNat 64 (4*(n+1)))
    (count : s.getReg .x15=.ofNat 64 (n+2)) (valid : accessValid (addr base (n+1)) 4=true) :
    let zero := (s.getWord32 (addr base (n+1))).toNat=0
    ∃ t, Steps image s (if zero then 6 else 7) (if zero then 6 else 7) t ∧
      t.pc=(if zero then entry else done) ∧ t.getReg .x18=.ofNat 64 (4*n) ∧ t.getReg .x15=.ofNat 64 (n+1) ∧
      RegsPreserved regs s t ∧ ∀ a,t.getMem a=s.getMem a

theorem loop {image : Image} {entry done base : Word} (step : Scan image entry done base)
    (n : Nat) (size : n≤256) (range : base.toNat+4*n+4≤MEMORY_BYTES) (aligned : base.toNat%4=0)
    (s : MachineState) (p : s.pc=entry) (baseReg : s.getReg .x7=base)
    (off : s.getReg .x18=.ofNat 64 (4*n)) (count : s.getReg .x15=.ofNat 64 (n+1)) :
    ∃ k t, Steps image s k k t ∧ k≤6*n+2 ∧ t.pc=done ∧
      t.getReg .x15=.ofNat 64 ((reads s base n).dropWhile (· == 0)).length ∧
      RegsPreserved regs s t ∧ ∀ a,t.getMem a=s.getMem a := by
  induction n generalizing s with
  | zero=>
    obtain ⟨t,run,final,digit,frame,mem⟩:=step.empty s p off
    exact ⟨2,t,run,by decide,final,digit,frame,mem⟩
  | succ n ih=>
    have rng : base.toNat+4*(n+1)+4≤16777216 :=range
    have av:=addr_nat base (n+1) (by omega)
    have va:=accessValid_of_nat (addr base (n+1)) 4 (by omega) (by omega)
    obtain ⟨u,run,pc,delta,len,regsEq,mem⟩:=step.next s n size p baseReg off count va
    by_cases h : (s.getWord32 (addr base (n+1))).toNat=0
    · simp only [h,if_true] at pc run
      obtain ⟨k,t,tail,bound,finish,top,frame,mem'⟩:=
        ih (by omega) (by omega) u pc ((regsEq .x7 (by decide)).trans baseReg) delta len
      rw [reads_congr s u base n mem] at top
      refine ⟨6+k,t,run.trans tail,by omega,finish,?_,fun r hr=>(frame r hr).trans (regsEq r hr),
        fun a=>(mem' a).trans (mem a)⟩
      simpa only [reads,h,List.dropWhile,beq_self_eq_true] using top
    · simp only [h,if_false] at pc run
      refine ⟨7,u,run,by omega,pc,?_,regsEq,mem⟩
      have nz : ((s.getWord32 (addr base (n+1))).toNat == 0)=false := by simp [h]
      simpa only [reads,List.dropWhile,nz,List.length_cons,reads_length] using len

#print axioms loop
end ShrincsGolfCandidate.Caps2833.PacketTrim
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory PacketArray PacketLongDiv PacketDigitControl
set_option autoImplicit false
set_option maxHeartbeats 600000
abbrev regs : List Reg := [.x9,.x15,.x18,.x19,.x20,.x21]

structure Passed (s t : MachineState) (trim base : Word) (n : Nat) : Prop where
  pc : t.pc=trim
  off : t.getReg .x18=BitVec.ofNat 64 (4*n)
  len : t.getReg .x15=BitVec.ofNat 64 (n+1)
  digit : (t.getReg .x9).toNat=value (reads s base n)%radix
  frame : RegsPreserved regs s t
  mem (a : Word) : t.getMem a=(writes s base (pass (reads s base n) 0).1).getMem a

private theorem to_small (r : Reg) (apart : r∉regs) :
    r∉startRegs ∧ r∉PacketPass.clob ∧ r∉stopRegs ∧ r∉PacketTrim.regs :=by
  cases r <;> first | exact False.elim (apart (by decide)) | decide

private theorem passRun {image : Image} {entry div trim : Word} (control : Controls image entry div (div+44#64) trim)
    (division : PacketQuotient.contracts image div) (s : MachineState) (n : Nat) (base : Word) (size : n≤256)
    (room : base.toNat+4*n+4≤MEMORY_BYTES) (aligned : base.toNat%4=0) (pc : s.pc=entry)
    (len : s.getReg .x15=BitVec.ofNat 64 n) (baseReg : s.getReg .x7=base)
    (mag : s.getReg .x30=BitVec.ofNat 64 magic) (neg : s.getReg .x8=BitVec.ofInt 64 (-36079)) :
  ∃ k c t,Steps image s k c t ∧ k≤8+11*n ∧ c≤8+17*n ∧ Passed s t trim base n := by
   by_cases zero : n=0
   · subst n
     obtain ⟨t,run,fin,r,off,count,fr,mem⟩:=control.empty s pc len
     exact ⟨5,5,t,run,by decide,by decide,fin,off,count,by rw [r];rfl,
       fun i h=>fr i (to_small i h).1,mem⟩
   · obtain ⟨u,start,dp,carry,uc,un,off,fre,startMem⟩:=control.positive s n (by omega) size pc len
     have readEq:=reads_congr s u base n startMem
     obtain ⟨v,run,after,_,digit,_,fr,write⟩:=division base n u (by omega) aligned room dp
       ((fre .x7 (by decide)).trans baseReg) off carry ((fre .x30 (by decide)).trans mag) ((fre .x8 (by decide)).trans neg)
     rw [readEq] at digit write
     obtain ⟨t,last,finish,top,delta,fr2,keep⟩:=control.finished v n size after ((fr .x15 (by decide)).trans uc) ((fr .x18 (by decide)).trans un)
     refine ⟨_,_,t,(start.trans run).trans last,by omega,by omega,finish,delta,top,?_,?_,?_⟩
     · rw [fr2 .x9 (by decide)];exact digit
     · intro i h;obtain ⟨h0,h1,h2,_⟩:=to_small i h;exact (fr2 i h2).trans ((fr i h1).trans (fre i h0))
     · intro a;exact (keep a).trans ((write a).trans (writes_congr s u base _ startMem a))

/-- The nonaligned packet expander's complete divide-and-trim phase for one output cell. -/
theorem run {image : Image} {entry div trim finish base : Word}
    (control : Controls image entry div (div+44#64) trim)
    (division : PacketQuotient.contracts image div) (scan : PacketTrim.Scan image trim finish base)
    (s : MachineState) (n : Nat) (size : n≤256) (room : base.toNat+4*n+4≤MEMORY_BYTES)
    (aligned : base.toNat%4=0) (pc : s.pc=entry) (count : s.getReg .x15=BitVec.ofNat 64 n)
    (baseReg : s.getReg .x7=base) (mag : s.getReg .x30=BitVec.ofNat 64 magic)
    (neg : s.getReg .x8=BitVec.ofInt 64 (-36079)) :
  let xs:=reads s base n
  let next:=remain xs 1
  ∃ k c t,Steps image s k c t ∧ k≤10+17*n ∧ c≤10+23*n ∧ t.pc=finish ∧
    t.getReg .x15=BitVec.ofNat 64 next.length ∧ (t.getReg .x9).toNat=value xs%radix ∧
    reads t base next.length=next ∧ RegsPreserved regs s t ∧
    ∀ a,t.getMem a=(writes s base (pass xs 0).1).getMem a :=by
  dsimp only
  obtain ⟨k,c,u,first,steps,cycles,st⟩:=passRun control division s n base size room aligned pc count baseReg mag neg
  obtain ⟨q,t,last,bound,done,top,frame,mem⟩:=PacketTrim.loop scan n size room aligned u st.pc
    ((st.frame .x7 (by decide)).trans baseReg) st.off st.len
  have length:=(pass_length (reads s base n) 0).trans (reads_length s base n)
  have readEq:=read_after_write s base (pass (reads s base n) 0).1 aligned (by
    rw [length];change base.toNat+4*n+4≤16777216 at room;omega) (pass_spec _ 0 (by decide) (words_bounded s base n)).2.1
  rw [length] at readEq
  have full := (reads_congr _ u base n st.mem).trans readEq
  have stable:=reads_padding u base n
  rw [full] at stable top
  refine ⟨_,_,t,first.trans last,by omega,by omega,done,top,?_,?_,?_,?_⟩
  · rw [frame .x9 (by decide)];exact st.digit
  · exact (reads_congr u t base _ mem).trans stable
  · intro j h;exact (frame j (to_small j h).2.2.2).trans (st.frame j h)
  · intro a;exact (mem a).trans (st.mem a)
#print axioms run
end ShrincsGolfCandidate.Caps2833.PacketDigit
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTrimKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketTrim
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

def b1b74Words : List (BitVec 32) := [0x00178793#32,0x00291913#32]
theorem b1b74At : CodeAt keygenImage 0x1b74#64 b1b74Words :=
  KG.Code.codeAt 733 b1b74Words (by decide) (by decide +kernel)
shrincs_block b1b74Sym := symRun {noAlias:=true} b1b74Words 0x1b74#64 3
abbrev b1b74 (s : MachineState) := b1b74Sym.res.toState s
theorem b1b74_steps (s : MachineState) (p : s.pc=0x1b74#64) (valid : b1b74Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1b74 s) :=
  symRun_sound b1b74Sym b1b74At s p valid


def b1b7cWords : List (BitVec 32) := [0x00090e63#32]
theorem b1b7cAt : CodeAt keygenImage 0x1b7c#64 b1b7cWords :=
  KG.Code.codeAt 735 b1b7cWords (by decide) (by decide +kernel)
shrincs_block b1b7cSym := symRun {noAlias:=true} b1b7cWords 0x1b7c#64 2
abbrev b1b7c (s : MachineState) := b1b7cSym.res.toState s
theorem b1b7c_steps (s : MachineState) (p : s.pc=0x1b7c#64) (valid : b1b7cSym.res.obligs s) :
    Steps keygenImage s 1 1 (b1b7c s) :=
  symRun_sound b1b7cSym b1b7cAt s p valid


def b1b80Words : List (BitVec 32) := [0x012389b3#32]
theorem b1b80At : CodeAt keygenImage 0x1b80#64 b1b80Words :=
  KG.Code.codeAt 736 b1b80Words (by decide) (by decide +kernel)
shrincs_block b1b80Sym := symRun {noAlias:=true} b1b80Words 0x1b80#64 2
abbrev b1b80 (s : MachineState) := b1b80Sym.res.toState s
theorem b1b80_steps (s : MachineState) (p : s.pc=0x1b80#64) (valid : b1b80Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1b80 s) :=
  symRun_sound b1b80Sym b1b80At s p valid


def b1b84Words : List (BitVec 32) := [0x0009a983#32]
theorem b1b84At : CodeAt keygenImage 0x1b84#64 b1b84Words :=
  KG.Code.codeAt 737 b1b84Words (by decide) (by decide +kernel)
def b1b84 (s : MachineState) := (s.setReg .x19 (LoadKind.read s (s.getReg .x19+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1b84_steps (s : MachineState) (p : s.pc=0x1b84#64) (valid : accessValid (s.getReg .x19+signExtend12 0#12) 4=true) :
    Steps keygenImage s 1 1 (b1b84 s) := by
  have hf : fetch keygenImage s=some (.base (.LW .x19 .x19 0#12)) := (CodeAt.fetch b1b84At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x19 .x19 0#12))=some (.load .w .x19 .x19 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl


def b1b88Words : List (BitVec 32) := [0xfff7879b#32,0xffc90913#32,0xfe0986e3#32]
theorem b1b88At : CodeAt keygenImage 0x1b88#64 b1b88Words :=
  KG.Code.codeAt 738 b1b88Words (by decide) (by decide +kernel)
shrincs_block b1b88Sym := symRun {noAlias:=true} b1b88Words 0x1b88#64 4
abbrev b1b88 (s : MachineState) := b1b88Sym.res.toState s
theorem b1b88_steps (s : MachineState) (p : s.pc=0x1b88#64) (valid : b1b88Sym.res.obligs s) :
    Steps keygenImage s 3 3 (b1b88 s) :=
  symRun_sound b1b88Sym b1b88At s p valid


def b1b94Words : List (BitVec 32) := [0x0080006f#32]
theorem b1b94At : CodeAt keygenImage 0x1b94#64 b1b94Words :=
  KG.Code.codeAt 741 b1b94Words (by decide) (by decide +kernel)
shrincs_block b1b94Sym := symRun {noAlias:=true} b1b94Words 0x1b94#64 2
abbrev b1b94 (s : MachineState) := b1b94Sym.res.toState s
theorem b1b94_steps (s : MachineState) (p : s.pc=0x1b94#64) (valid : b1b94Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1b94 s) :=
  symRun_sound b1b94Sym b1b94At s p valid


def b1b98Words : List (BitVec 32) := [0x00000793#32]
theorem b1b98At : CodeAt keygenImage 0x1b98#64 b1b98Words :=
  KG.Code.codeAt 742 b1b98Words (by decide) (by decide +kernel)
shrincs_block b1b98Sym := symRun {noAlias:=true} b1b98Words 0x1b98#64 2
abbrev b1b98 (s : MachineState) := b1b98Sym.res.toState s
theorem b1b98_steps (s : MachineState) (p : s.pc=0x1b98#64) (valid : b1b98Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1b98 s) :=
  symRun_sound b1b98Sym b1b98At s p valid


end ShrincsGolfCandidate.Caps2833.PacketTrimKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTrimKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketTrim PacketTrimFacts
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def afterGuard (s : MachineState) := b1b7c s
def effective (s : MachineState) := b1b80 (afterGuard s)
def loaded (s : MachineState) := b1b84 (effective s)
def checked (s : MachineState) := b1b88 (loaded s)
def stopped (s : MachineState) := b1b94 (checked s)

theorem checked_frame (s : MachineState) : RegsPreserved regs s (checked s) :=by
  have f0 : RegsPreserved regs s (afterGuard s) := SymState.regsPreserved (by decide) _ _
  have f1 : RegsPreserved regs (afterGuard s) (effective s) := SymState.regsPreserved (by decide) _ _
  have f2 : RegsPreserved regs (effective s) (loaded s) :=
    setReg_regsPreserved (rd:=.x19) (by decide) _ _
  have f3 : RegsPreserved regs (loaded s) (checked s) := SymState.regsPreserved (by decide) _ _
  exact fun j hj=>(f3 j hj).trans ((f2 j hj).trans ((f1 j hj).trans (f0 j hj)))

end ShrincsGolfCandidate.Caps2833.PacketTrimKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTrimKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketTrim PacketTrimFacts
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem word_dec : ∀ i:Fin 256,
    BinOp.eval (.w .add) (BitVec.ofNat 64 (i.val+2)) 0xffffffffffffffff#64=BitVec.ofNat 64 (i.val+1) :=by decide +kernel
private theorem dec_at (u:MachineState) : (b1b88 u).getReg .x15=BinOp.eval (.w .add) (u.getReg .x15) 0xffffffffffffffff#64:=rfl
private theorem load_keeps (u:MachineState) : (loaded u).getReg .x15=u.getReg .x15:=rfl

theorem concrete (base : Word) : Scan keygenImage 0x1b7c#64 0x1b9c#64 base where
  empty s pc off := by
    have a:=b1b7c_steps s pc (by trivial)
    have go : (b1b7c s).pc=0x1b98#64 := by
      change (if s.getReg .x18 == 0#64 then 0x1b98#64 else 0x1b80#64)=_;rw [off];rfl
    have b:=b1b98_steps _ go (by trivial)
    refine ⟨_,a.trans b,rfl,rfl,?_,fun _=>rfl⟩
    have h1 : RegsPreserved regs s (b1b7c s) := SymState.regsPreserved (by decide) s _
    have h2 : RegsPreserved regs (b1b7c s) (b1b98 (b1b7c s)) := SymState.regsPreserved (by decide) _ _
    exact fun i hi=>(h2 i hi).trans (h1 i hi)
  next s n size pc baseReg off count valid := by
    have a:=b1b7c_steps s pc (by trivial)
    have nonzero : BitVec.ofNat 64 (4*(n+1))≠0#64 := by
      intro e;have k:=congrArg BitVec.toNat e;change (4*(n+1))%2^64=0 at k;omega
    have go : (afterGuard s).pc=0x1b80#64 := by
      change (if s.getReg .x18 == 0#64 then 0x1b98#64 else 0x1b80#64)=_;rw [off];simp [nonzero]
    have b:=b1b80_steps _ go (by trivial)
    have ap : (effective s).getReg .x19+signExtend12 0#12=addr base (n+1) := by
      change (s.getReg .x7+s.getReg .x18)+0#64=_;rw [baseReg,off,BitVec.add_zero];rfl
    have c:=b1b84_steps (effective s) rfl (by rw [ap];exact valid)
    have d:=b1b88_steps (loaded s) rfl (by trivial)
    have hSteps:=((a.trans b).trans c).trans d
    have mem : ∀ a,(checked s).getMem a=s.getMem a := fun _=>rfl
    have frame:=checked_frame s
    have sub : (checked s).getReg .x18=.ofNat 64 (4*n) := by
      change s.getReg .x18+0xfffffffffffffffc#64=_;rw [off];exact sub_off n
    have len : (checked s).getReg .x15=.ofNat 64 (n+1) := by
      exact (dec_at (loaded s)).trans ((congrArg (fun w=>BinOp.eval (.w .add) w 0xffffffffffffffff#64) ((load_keeps s).trans count)).trans (word_dec ⟨n,by omega⟩))
    have raw : (loaded s).getReg .x19=(s.getWord32 (addr base (n+1))).signExtend 64 := by
      change LoadKind.read (effective s) ((effective s).getReg .x19+signExtend12 0#12) .w=_
      rw [ap];rfl
    have branch : (checked s).pc=(if (s.getWord32 (addr base (n+1))).toNat=0 then 0x1b7c#64 else 0x1b94#64) := by
      change (if (loaded s).getReg .x19 == 0#64 then 0x1b7c#64 else 0x1b94#64)=_
      rw [raw];simp only [beq_iff_eq];by_cases z:(s.getWord32 (addr base (n+1))).toNat=0
      · have hz:(s.getWord32 (addr base (n+1))).signExtend 64=0#64 := (test_signed _).mpr z
        rw [if_pos hz,if_pos z]
      · have hz:(s.getWord32 (addr base (n+1))).signExtend 64≠0#64 := fun eq=>z ((test_signed _).mp eq)
        rw [if_neg hz,if_neg z]
    by_cases zero : (s.getWord32 (addr base (n+1))).toNat=0
    · simp only [zero,if_true] at branch ⊢
      exact ⟨_,hSteps,branch,sub,len,frame,mem⟩
    · simp only [zero,if_false] at branch ⊢
      have e:=b1b94_steps (checked s) branch (by trivial)
      have last : RegsPreserved regs (checked s) (b1b94 (checked s)):=SymState.regsPreserved (by decide) _ _
      exact ⟨_,hSteps.trans e,rfl,sub,len,fun r h=>(last r h).trans (frame r h),mem⟩

#print axioms concrete
end ShrincsGolfCandidate.Caps2833.PacketTrimKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDigitKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
noncomputable abbrev physical (base : Word) := @PacketDigit.run keygenImage 0x1b28#64 0x1b3c#64 0x1b7c#64 0x1b9c#64 base control PacketQuotient.keygen (PacketTrimKeygen.concrete base)
#print axioms physical
end ShrincsGolfCandidate.Caps2833.PacketDigitKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTrimSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketTrim
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

def b1b74Words : List (BitVec 32) := [0x00178793#32,0x00291913#32]
theorem b1b74At : CodeAt signImage 0x3f34#64 b1b74Words :=
  Signer.Code.codeAt 3021 b1b74Words (by decide) (by decide +kernel)
shrincs_block b1b74Sym := symRun {noAlias:=true} b1b74Words 0x3f34#64 3
abbrev b1b74 (s : MachineState) := b1b74Sym.res.toState s
theorem b1b74_steps (s : MachineState) (p : s.pc=0x3f34#64) (valid : b1b74Sym.res.obligs s) :
    Steps signImage s 2 2 (b1b74 s) :=
  symRun_sound b1b74Sym b1b74At s p valid


def b1b7cWords : List (BitVec 32) := [0x00090e63#32]
theorem b1b7cAt : CodeAt signImage 0x3f3c#64 b1b7cWords :=
  Signer.Code.codeAt 3023 b1b7cWords (by decide) (by decide +kernel)
shrincs_block b1b7cSym := symRun {noAlias:=true} b1b7cWords 0x3f3c#64 2
abbrev b1b7c (s : MachineState) := b1b7cSym.res.toState s
theorem b1b7c_steps (s : MachineState) (p : s.pc=0x3f3c#64) (valid : b1b7cSym.res.obligs s) :
    Steps signImage s 1 1 (b1b7c s) :=
  symRun_sound b1b7cSym b1b7cAt s p valid


def b1b80Words : List (BitVec 32) := [0x012389b3#32]
theorem b1b80At : CodeAt signImage 0x3f40#64 b1b80Words :=
  Signer.Code.codeAt 3024 b1b80Words (by decide) (by decide +kernel)
shrincs_block b1b80Sym := symRun {noAlias:=true} b1b80Words 0x3f40#64 2
abbrev b1b80 (s : MachineState) := b1b80Sym.res.toState s
theorem b1b80_steps (s : MachineState) (p : s.pc=0x3f40#64) (valid : b1b80Sym.res.obligs s) :
    Steps signImage s 1 1 (b1b80 s) :=
  symRun_sound b1b80Sym b1b80At s p valid


def b1b84Words : List (BitVec 32) := [0x0009a983#32]
theorem b1b84At : CodeAt signImage 0x3f44#64 b1b84Words :=
  Signer.Code.codeAt 3025 b1b84Words (by decide) (by decide +kernel)
def b1b84 (s : MachineState) := (s.setReg .x19 (LoadKind.read s (s.getReg .x19+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1b84_steps (s : MachineState) (p : s.pc=0x3f44#64) (valid : accessValid (s.getReg .x19+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1b84 s) := by
  have hf : fetch signImage s=some (.base (.LW .x19 .x19 0#12)) := (CodeAt.fetch b1b84At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x19 .x19 0#12))=some (.load .w .x19 .x19 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl


def b1b88Words : List (BitVec 32) := [0xfff7879b#32,0xffc90913#32,0xfe0986e3#32]
theorem b1b88At : CodeAt signImage 0x3f48#64 b1b88Words :=
  Signer.Code.codeAt 3026 b1b88Words (by decide) (by decide +kernel)
shrincs_block b1b88Sym := symRun {noAlias:=true} b1b88Words 0x3f48#64 4
abbrev b1b88 (s : MachineState) := b1b88Sym.res.toState s
theorem b1b88_steps (s : MachineState) (p : s.pc=0x3f48#64) (valid : b1b88Sym.res.obligs s) :
    Steps signImage s 3 3 (b1b88 s) :=
  symRun_sound b1b88Sym b1b88At s p valid


def b1b94Words : List (BitVec 32) := [0x0080006f#32]
theorem b1b94At : CodeAt signImage 0x3f54#64 b1b94Words :=
  Signer.Code.codeAt 3029 b1b94Words (by decide) (by decide +kernel)
shrincs_block b1b94Sym := symRun {noAlias:=true} b1b94Words 0x3f54#64 2
abbrev b1b94 (s : MachineState) := b1b94Sym.res.toState s
theorem b1b94_steps (s : MachineState) (p : s.pc=0x3f54#64) (valid : b1b94Sym.res.obligs s) :
    Steps signImage s 1 1 (b1b94 s) :=
  symRun_sound b1b94Sym b1b94At s p valid


def b1b98Words : List (BitVec 32) := [0x00000793#32]
theorem b1b98At : CodeAt signImage 0x3f58#64 b1b98Words :=
  Signer.Code.codeAt 3030 b1b98Words (by decide) (by decide +kernel)
shrincs_block b1b98Sym := symRun {noAlias:=true} b1b98Words 0x3f58#64 2
abbrev b1b98 (s : MachineState) := b1b98Sym.res.toState s
theorem b1b98_steps (s : MachineState) (p : s.pc=0x3f58#64) (valid : b1b98Sym.res.obligs s) :
    Steps signImage s 1 1 (b1b98 s) :=
  symRun_sound b1b98Sym b1b98At s p valid


end ShrincsGolfCandidate.Caps2833.PacketTrimSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTrimSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketTrim PacketTrimFacts
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def afterGuard (s : MachineState) := b1b7c s
def effective (s : MachineState) := b1b80 (afterGuard s)
def loaded (s : MachineState) := b1b84 (effective s)
def checked (s : MachineState) := b1b88 (loaded s)
def stopped (s : MachineState) := b1b94 (checked s)

theorem checked_frame (s : MachineState) : RegsPreserved regs s (checked s) :=by
  have f0 : RegsPreserved regs s (afterGuard s) := SymState.regsPreserved (by decide) _ _
  have f1 : RegsPreserved regs (afterGuard s) (effective s) := SymState.regsPreserved (by decide) _ _
  have f2 : RegsPreserved regs (effective s) (loaded s) :=
    setReg_regsPreserved (rd:=.x19) (by decide) _ _
  have f3 : RegsPreserved regs (loaded s) (checked s) := SymState.regsPreserved (by decide) _ _
  exact fun j hj=>(f3 j hj).trans ((f2 j hj).trans ((f1 j hj).trans (f0 j hj)))

end ShrincsGolfCandidate.Caps2833.PacketTrimSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTrimSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketTrim PacketTrimFacts
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem word_dec : ∀ i:Fin 256,
    BinOp.eval (.w .add) (BitVec.ofNat 64 (i.val+2)) 0xffffffffffffffff#64=BitVec.ofNat 64 (i.val+1) :=by decide +kernel
private theorem dec_at (u:MachineState) : (b1b88 u).getReg .x15=BinOp.eval (.w .add) (u.getReg .x15) 0xffffffffffffffff#64:=rfl
private theorem load_keeps (u:MachineState) : (loaded u).getReg .x15=u.getReg .x15:=rfl

theorem concrete (base : Word) : Scan signImage 0x3f3c#64 0x3f5c#64 base where
  empty s pc off := by
    have a:=b1b7c_steps s pc (by trivial)
    have go : (b1b7c s).pc=0x3f58#64 := by
      change (if s.getReg .x18 == 0#64 then 0x3f58#64 else 0x3f40#64)=_;rw [off];rfl
    have b:=b1b98_steps _ go (by trivial)
    refine ⟨_,a.trans b,rfl,rfl,?_,fun _=>rfl⟩
    have h1 : RegsPreserved regs s (b1b7c s) := SymState.regsPreserved (by decide) s _
    have h2 : RegsPreserved regs (b1b7c s) (b1b98 (b1b7c s)) := SymState.regsPreserved (by decide) _ _
    exact fun i hi=>(h2 i hi).trans (h1 i hi)
  next s n size pc baseReg off count valid := by
    have a:=b1b7c_steps s pc (by trivial)
    have nonzero : BitVec.ofNat 64 (4*(n+1))≠0#64 := by
      intro e;have k:=congrArg BitVec.toNat e;change (4*(n+1))%2^64=0 at k;omega
    have go : (afterGuard s).pc=0x3f40#64 := by
      change (if s.getReg .x18 == 0#64 then 0x3f58#64 else 0x3f40#64)=_;rw [off];simp [nonzero]
    have b:=b1b80_steps _ go (by trivial)
    have ap : (effective s).getReg .x19+signExtend12 0#12=addr base (n+1) := by
      change (s.getReg .x7+s.getReg .x18)+0#64=_;rw [baseReg,off,BitVec.add_zero];rfl
    have c:=b1b84_steps (effective s) rfl (by rw [ap];exact valid)
    have d:=b1b88_steps (loaded s) rfl (by trivial)
    have hSteps:=((a.trans b).trans c).trans d
    have mem : ∀ a,(checked s).getMem a=s.getMem a := fun _=>rfl
    have frame:=checked_frame s
    have sub : (checked s).getReg .x18=.ofNat 64 (4*n) := by
      change s.getReg .x18+0xfffffffffffffffc#64=_;rw [off];exact sub_off n
    have len : (checked s).getReg .x15=.ofNat 64 (n+1) := by
      exact (dec_at (loaded s)).trans ((congrArg (fun w=>BinOp.eval (.w .add) w 0xffffffffffffffff#64) ((load_keeps s).trans count)).trans (word_dec ⟨n,by omega⟩))
    have raw : (loaded s).getReg .x19=(s.getWord32 (addr base (n+1))).signExtend 64 := by
      change LoadKind.read (effective s) ((effective s).getReg .x19+signExtend12 0#12) .w=_
      rw [ap];rfl
    have branch : (checked s).pc=(if (s.getWord32 (addr base (n+1))).toNat=0 then 0x3f3c#64 else 0x3f54#64) := by
      change (if (loaded s).getReg .x19 == 0#64 then 0x3f3c#64 else 0x3f54#64)=_
      rw [raw];simp only [beq_iff_eq];by_cases z:(s.getWord32 (addr base (n+1))).toNat=0
      · have hz:(s.getWord32 (addr base (n+1))).signExtend 64=0#64 := (test_signed _).mpr z
        rw [if_pos hz,if_pos z]
      · have hz:(s.getWord32 (addr base (n+1))).signExtend 64≠0#64 := fun eq=>z ((test_signed _).mp eq)
        rw [if_neg hz,if_neg z]
    by_cases zero : (s.getWord32 (addr base (n+1))).toNat=0
    · simp only [zero,if_true] at branch ⊢
      exact ⟨_,hSteps,branch,sub,len,frame,mem⟩
    · simp only [zero,if_false] at branch ⊢
      have e:=b1b94_steps (checked s) branch (by trivial)
      have last : RegsPreserved regs (checked s) (b1b94 (checked s)):=SymState.regsPreserved (by decide) _ _
      exact ⟨_,hSteps.trans e,rfl,sub,len,fun r h=>(last r h).trans (frame r h),mem⟩

#print axioms concrete
end ShrincsGolfCandidate.Caps2833.PacketTrimSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketDigitSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
noncomputable abbrev physical (base : Word) := @PacketDigit.run signImage 0x3ee8#64 0x3efc#64 0x3f3c#64 0x3f5c#64 base control PacketQuotient.sign (PacketTrimSign.concrete base)
#print axioms physical
end ShrincsGolfCandidate.Caps2833.PacketDigitSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000

abbrev regs : List Reg := [.x12]
def offset (p : Word) (n : Nat) : Word := p+BitVec.ofNat 64 (24*n)
def triple (s : MachineState) (p : Word) := ((s.setMem (p+16#64) 0).setMem (p+8#64) 0).setMem p 0

def cleared (s : MachineState) (p : Word) : Nat → MachineState
| 0=>s
| n+1=>cleared (triple s p) (p+24#64) n

private theorem congr_triple (s t : MachineState) (p : Word) (m : ∀ a,t.getMem a=s.getMem a) (a : Word) :
  (triple t p).getMem a=(triple s p).getMem a :=by
  by_cases x0 : a=p
  · subst a;simp [triple]
  by_cases x1 : a=p+8#64
  · subst a;simp only [triple,MachineState.getMem_setMem_ne x0,MachineState.getMem_setMem_eq]
  by_cases x2 : a=p+16#64
  · subst a;simp only [triple,MachineState.getMem_setMem_ne x0,MachineState.getMem_setMem_ne x1,MachineState.getMem_setMem_eq]
  simp only [triple,MachineState.getMem_setMem_ne x0,MachineState.getMem_setMem_ne x1,MachineState.getMem_setMem_ne x2,m]

theorem congr_cleared (s t : MachineState) (p : Word) (n : Nat) (m : ∀ a,t.getMem a=s.getMem a) (a : Word) :
  (cleared t p n).getMem a=(cleared s p n).getMem a :=by
  induction n generalizing s t p with
  | zero=>exact m a
  | succ n ih=>exact ih _ _ _ (congr_triple s t p m)

structure Site (image : Image) (B : Word) : Prop where
  one (s : MachineState) (p : Word) (hp : s.pc=B) (outReg : s.getReg .x12=p)
      (a0 : accessValid p 8=true) (a1 : accessValid (p+8#64) 8=true) (a2 : accessValid (p+16#64) 8=true) :
    ∃ t,Steps image s 5 5 t ∧ t.pc=(if p+24#64=s.getReg .x10 then B+20#64 else B) ∧
      t.getReg .x12=p+24#64 ∧ RegsPreserved regs s t ∧ ∀ x,t.getMem x=(triple s p).getMem x

/-- The actual second high product computes the exclusive end of the output area. -/
private theorem span_table : ∀ i:Fin 513, rv64_mulhu (BitVec.ofNat 64 (i.val*2^32)) (BitVec.ofNat 64 (3*2^35))=BitVec.ofNat 64 (24*i.val) :=by decide +kernel

theorem span (g : Nat) (size : g≤512) : rv64_mulhu (BitVec.ofNat 64 (g*2^32)) (BitVec.ofNat 64 (3*2^35))=BitVec.ofNat 64 (24*g) :=
  span_table ⟨g,by omega⟩

theorem run {image : Image} {B : Word} (site : Site image B) (s : MachineState) (p : Word) (n : Nat)
    (pc : s.pc=if n=0 then B+20#64 else B) (wr : s.getReg .x12=p) (stop : s.getReg .x10=offset p n)
    (aligned : p.toNat%8=0) (room : p.toNat+24*n≤MEMORY_BYTES) :
    ∃ t,Steps image s (5*n) (5*n) t ∧ t.pc=B+20#64 ∧ RegsPreserved regs s t ∧
      ∀ a,t.getMem a=(cleared s p n).getMem a := by
  induction n generalizing s p with
  | zero=>exact ⟨s,Steps.refl _,pc,RegsPreserved.refl regs s,fun _=>rfl⟩
  | succ n ih=>
    have limit : p.toNat+24*(n+1)≤16777216:=room
    have plus (j : Nat) (jlim : j≤24) : (p+BitVec.ofNat 64 j).toNat=p.toNat+j :=by
      simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
    have e8 : (p+8#64).toNat=p.toNat+8:=plus 8 (by decide)
    have e16 : (p+16#64).toNat=p.toNat+16:=plus 16 (by decide)
    have e24 : (p+24#64).toNat=p.toNat+24:=plus 24 le_rfl
    obtain ⟨u,first,toPC,out,frame,mem⟩:=site.one s p pc wr
      (accessValid_of_nat _ _ (by change _≤16777216;omega) aligned)
      (accessValid_of_nat _ _ (by change _≤16777216;omega) (by omega))
      (accessValid_of_nat _ _ (by change _≤16777216;omega) (by omega))
    have off : offset p (n+1)=offset (p+24#64) n :=by unfold offset;rw [show 24*(n+1)=24+24*n by omega,BitVec.ofNat_add,←BitVec.add_assoc]
    have en : (offset p (n+1)).toNat=p.toNat+24*(n+1) :=by simp only [offset,BitVec.toNat_add,BitVec.toNat_ofNat];omega
    have test : p+24#64=s.getReg .x10 ↔ n=0 :=by
      rw [stop];constructor
      · intro e;have j:=congrArg BitVec.toNat e;rw [e24,en] at j;omega
      · rintro rfl;rfl
    have after : u.pc=(if n=0 then B+20#64 else B) :=by simpa only [test] using toPC
    obtain ⟨t,run,final,fr,keep⟩:=ih u (p+24#64) after out ((frame .x10 (by decide)).trans (stop.trans off)) (by omega) (by change _≤16777216;omega)
    exact ⟨t,(first.trans run).of_eq (by omega) (by omega),final,fun i h=>(fr i h).trans (frame i h),fun a=>(keep a).trans (congr_cleared _ u _ _ mem a)⟩

#print axioms span
#print axioms run
end ShrincsGolfCandidate.Caps2833.PacketZero
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketVerdictKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000

def b1c2cWords : List (BitVec 32) := [0x04e79a63#32]
theorem b1c2cAt : CodeAt keygenImage 0x1c2c#64 b1c2cWords :=
  KG.Code.codeAt 779 b1c2cWords (by decide) (by decide +kernel)
shrincs_block b1c2cSym := symRun {noAlias:=true} b1c2cWords 0x1c2c#64 2
abbrev b1c2c (s : MachineState) := b1c2cSym.res.toState s
theorem b1c2c_steps (s : MachineState) (p : s.pc=0x1c2c#64) (valid : b1c2cSym.res.obligs s) :
    Steps keygenImage s 1 1 (b1c2c s) :=
  symRun_sound b1c2cSym b1c2cAt s p valid


def b1c30Words : List (BitVec 32) := [0x01010513#32]
theorem b1c30At : CodeAt keygenImage 0x1c30#64 b1c30Words :=
  KG.Code.codeAt 780 b1c30Words (by decide) (by decide +kernel)
shrincs_block b1c30Sym := symRun {noAlias:=true} b1c30Words 0x1c30#64 2
abbrev b1c30 (s : MachineState) := b1c30Sym.res.toState s
theorem b1c30_steps (s : MachineState) (p : s.pc=0x1c30#64) (valid : b1c30Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1c30 s) :=
  symRun_sound b1c30Sym b1c30At s p valid


def b1c50Words : List (BitVec 32) := [0x00100693#32,0x02058863#32]
theorem b1c50At : CodeAt keygenImage 0x1c50#64 b1c50Words :=
  KG.Code.codeAt 788 b1c50Words (by decide) (by decide +kernel)
shrincs_block b1c50Sym := symRun {noAlias:=true} b1c50Words 0x1c50#64 3
abbrev b1c50 (s : MachineState) := b1c50Sym.res.toState s
theorem b1c50_steps (s : MachineState) (p : s.pc=0x1c50#64) (valid : b1c50Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1c50 s) :=
  symRun_sound b1c50Sym b1c50At s p valid

def b1c58Words : List (BitVec 32) := [0x00300513#32,0x02351513#32,0x02a83533#32,0x00a60533#32]
theorem b1c58At : CodeAt keygenImage 0x1c58#64 b1c58Words :=
  KG.Code.codeAt 790 b1c58Words (by decide) (by decide +kernel)
shrincs_block b1c58Sym := symRun {noAlias:=true} b1c58Words 0x1c58#64 5
abbrev b1c58 (s : MachineState) := b1c58Sym.res.toState s
theorem b1c58_steps (s : MachineState) (p : s.pc=0x1c58#64) (valid : b1c58Sym.res.obligs s) :
    Steps keygenImage s 4 7 (b1c58 s) :=
  symRun_sound b1c58Sym b1c58At s p valid


def b1c7cWords : List (BitVec 32) := [0x0080006f#32]
theorem b1c7cAt : CodeAt keygenImage 0x1c7c#64 b1c7cWords :=
  KG.Code.codeAt 799 b1c7cWords (by decide) (by decide +kernel)
shrincs_block b1c7cSym := symRun {noAlias:=true} b1c7cWords 0x1c7c#64 2
abbrev b1c7c (s : MachineState) := b1c7cSym.res.toState s
theorem b1c7c_steps (s : MachineState) (p : s.pc=0x1c7c#64) (valid : b1c7cSym.res.obligs s) :
    Steps keygenImage s 1 1 (b1c7c s) :=
  symRun_sound b1c7cSym b1c7cAt s p valid


def b1c80Words : List (BitVec 32) := [0x00000693#32]
theorem b1c80At : CodeAt keygenImage 0x1c80#64 b1c80Words :=
  KG.Code.codeAt 800 b1c80Words (by decide) (by decide +kernel)
shrincs_block b1c80Sym := symRun {noAlias:=true} b1c80Words 0x1c80#64 2
abbrev b1c80 (s : MachineState) := b1c80Sym.res.toState s
theorem b1c80_steps (s : MachineState) (p : s.pc=0x1c80#64) (valid : b1c80Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1c80 s) :=
  symRun_sound b1c80Sym b1c80At s p valid

end ShrincsGolfCandidate.Caps2833.PacketVerdictKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketVerdictSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000

def b1c2cWords : List (BitVec 32) := [0x04e79a63#32]
theorem b1c2cAt : CodeAt signImage 0x3fec#64 b1c2cWords :=
  Signer.Code.codeAt 3067 b1c2cWords (by decide) (by decide +kernel)
shrincs_block b1c2cSym := symRun {noAlias:=true} b1c2cWords 0x3fec#64 2
abbrev b1c2c (s : MachineState) := b1c2cSym.res.toState s
theorem b1c2c_steps (s : MachineState) (p : s.pc=0x3fec#64) (valid : b1c2cSym.res.obligs s) :
    Steps signImage s 1 1 (b1c2c s) :=
  symRun_sound b1c2cSym b1c2cAt s p valid


def b1c30Words : List (BitVec 32) := [0x01010513#32]
theorem b1c30At : CodeAt signImage 0x3ff0#64 b1c30Words :=
  Signer.Code.codeAt 3068 b1c30Words (by decide) (by decide +kernel)
shrincs_block b1c30Sym := symRun {noAlias:=true} b1c30Words 0x3ff0#64 2
abbrev b1c30 (s : MachineState) := b1c30Sym.res.toState s
theorem b1c30_steps (s : MachineState) (p : s.pc=0x3ff0#64) (valid : b1c30Sym.res.obligs s) :
    Steps signImage s 1 1 (b1c30 s) :=
  symRun_sound b1c30Sym b1c30At s p valid


def b1c50Words : List (BitVec 32) := [0x00100693#32,0x02058863#32]
theorem b1c50At : CodeAt signImage 0x4010#64 b1c50Words :=
  Signer.Code.codeAt 3076 b1c50Words (by decide) (by decide +kernel)
shrincs_block b1c50Sym := symRun {noAlias:=true} b1c50Words 0x4010#64 3
abbrev b1c50 (s : MachineState) := b1c50Sym.res.toState s
theorem b1c50_steps (s : MachineState) (p : s.pc=0x4010#64) (valid : b1c50Sym.res.obligs s) :
    Steps signImage s 2 2 (b1c50 s) :=
  symRun_sound b1c50Sym b1c50At s p valid

def b1c58Words : List (BitVec 32) := [0x00300513#32,0x02351513#32,0x02a83533#32,0x00a60533#32]
theorem b1c58At : CodeAt signImage 0x4018#64 b1c58Words :=
  Signer.Code.codeAt 3078 b1c58Words (by decide) (by decide +kernel)
shrincs_block b1c58Sym := symRun {noAlias:=true} b1c58Words 0x4018#64 5
abbrev b1c58 (s : MachineState) := b1c58Sym.res.toState s
theorem b1c58_steps (s : MachineState) (p : s.pc=0x4018#64) (valid : b1c58Sym.res.obligs s) :
    Steps signImage s 4 7 (b1c58 s) :=
  symRun_sound b1c58Sym b1c58At s p valid


def b1c7cWords : List (BitVec 32) := [0x0080006f#32]
theorem b1c7cAt : CodeAt signImage 0x403c#64 b1c7cWords :=
  Signer.Code.codeAt 3087 b1c7cWords (by decide) (by decide +kernel)
shrincs_block b1c7cSym := symRun {noAlias:=true} b1c7cWords 0x403c#64 2
abbrev b1c7c (s : MachineState) := b1c7cSym.res.toState s
theorem b1c7c_steps (s : MachineState) (p : s.pc=0x403c#64) (valid : b1c7cSym.res.obligs s) :
    Steps signImage s 1 1 (b1c7c s) :=
  symRun_sound b1c7cSym b1c7cAt s p valid


def b1c80Words : List (BitVec 32) := [0x00000693#32]
theorem b1c80At : CodeAt signImage 0x4040#64 b1c80Words :=
  Signer.Code.codeAt 3088 b1c80Words (by decide) (by decide +kernel)
shrincs_block b1c80Sym := symRun {noAlias:=true} b1c80Words 0x4040#64 2
abbrev b1c80 (s : MachineState) := b1c80Sym.res.toState s
theorem b1c80_steps (s : MachineState) (p : s.pc=0x4040#64) (valid : b1c80Sym.res.obligs s) :
    Steps signImage s 1 1 (b1c80 s) :=
  symRun_sound b1c80Sym b1c80At s p valid

end ShrincsGolfCandidate.Caps2833.PacketVerdictSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketZeroKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxHeartbeats 450000

def b1c68Words : List (BitVec 32) := [0x00063823#32,0x00063423#32,0x00063023#32,0x01860613#32,0xfea618e3#32]
theorem b1c68At : CodeAt keygenImage 0x1c68#64 b1c68Words :=
  KG.Code.codeAt 794 b1c68Words (by decide) (by decide +kernel)
shrincs_block b1c68Sym := symRun {noAlias:=true} b1c68Words 0x1c68#64 6
abbrev b1c68 (s : MachineState) := b1c68Sym.res.toState s
theorem b1c68_steps (s : MachineState) (p : s.pc=0x1c68#64) (valid : b1c68Sym.res.obligs s) :
    Steps keygenImage s 5 5 (b1c68 s) :=
  symRun_sound b1c68Sym b1c68At s p valid


end ShrincsGolfCandidate.Caps2833.PacketZeroKeygen
end
