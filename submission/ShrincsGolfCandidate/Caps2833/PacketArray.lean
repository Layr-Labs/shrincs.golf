import ShrincsGolfCandidate.Caps2833.KeygenRodata
import ShrincsGolfCandidate.Caps2833.PacketModel
import ShrincsGolfCandidate.Caps2833.KG.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.Base
import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.PacketArray
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel
set_option autoImplicit false
set_option maxHeartbeats 450000

theorem words_bounded (s : MachineState) (base : Word) (n : Nat) :
    ∀ x∈reads s base n,x<limbBase := by
  induction n with
  | zero=>simp [reads]
  | succ n ih=>
    intro x h
    rcases (List.mem_cons.mp h) with h|h
    · subst x;exact (s.getWord32 _).isLt
    · exact ih _ h

theorem above (s : MachineState) (base : Word) (qs : List Nat) (i : Nat)
    (aligned : base.toNat%4=0) (large : qs.length < i) (noWrap : base.toNat+4*i<2^64) :
    (writes s base qs).getWord32 (addr base i)=s.getWord32 (addr base i) := by
  induction qs generalizing s with
  | nil=>rfl
  | cons q qs ih=>
    have h : qs.length + 1 < i :=large
    rw [writes,ih _ (by omega)]
    have hi:=addr_nat base i noWrap
    have hj:=addr_nat base (qs.length+1) (by omega)
    exact getWord32_setWord32_ne _ _ _ _ (by omega) (by omega) (fun e=>by have k:=congrArg BitVec.toNat e;omega)

/-- Reading back exactly the physical write interval recovers every quotient limb. -/
theorem read_after_write (s : MachineState) (base : Word) (qs : List Nat)
    (aligned : base.toNat%4=0) (noWrap : base.toNat+4*qs.length<2^64) (digits : ∀ q∈qs,q<limbBase) :
    reads (writes s base qs) base qs.length=qs := by
  induction qs generalizing s with
  | nil=>rfl
  | cons q qs ih=>
    let u:=s.setWord32 (addr base (qs.length+1)) (.ofNat 32 q)
    have hq:=digits q (by simp)
    change ((writes u base qs).getWord32 (addr base (qs.length+1))).toNat :: reads (writes u base qs) base qs.length = _
    rw [above u base qs (qs.length+1) aligned (Nat.lt_succ_self _) noWrap]
    have top : (u.getWord32 (addr base (qs.length+1))).toNat=q := by
      rw [show u.getWord32 (addr base (qs.length+1))=BitVec.ofNat 32 q from getWord32_setWord32_eq ..]
      exact Nat.mod_eq_of_lt hq
    rw [top,ih u (by change base.toNat+4*(qs.length+1)<2^64 at noWrap;omega) (fun d hd=>digits d (by simp [hd]))]

theorem reads_padding (s : MachineState) (base : Word) (n : Nat) :
    reads s base ((reads s base n).dropWhile (· == 0)).length = (reads s base n).dropWhile (· == 0) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    by_cases h : (s.getWord32 (addr base (n+1))).toNat=0
    · simpa only [reads,h,List.dropWhile,beq_self_eq_true] using ih
    · have nz : ((s.getWord32 (addr base (n+1))).toNat == 0)=false := by simp [h]
      conv_rhs=>rw [reads];simp only [List.dropWhile,nz]
      rw [show ((reads s base (n+1)).dropWhile (· == 0)).length=n+1 by simp only [reads,List.dropWhile,nz,List.length_cons,reads_length]]
      rfl

#print axioms read_after_write
#print axioms reads_padding
end ShrincsGolfCandidate.Caps2833.PacketArray
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCompare
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory
set_option autoImplicit false
set_option maxHeartbeats 230000

/-- Order of the sequential threshold test is least significant limb first. -/
def words (s : MachineState) (p : Word) : Nat → List (BitVec 32)
| 0=>[]
| n+1=>s.getWord32 p::words s (p+4#64) n

theorem words_congr (s t : MachineState) (p : Word) (n : Nat) (m : ∀ a,t.getMem a=s.getMem a) :
  words t p n=words s p n :=by
  induction n generalizing p with
  | zero=>rfl
  | succ n ih=>rw [words,words,ih];simp only [MachineState.getWord32,m]

abbrev regs : List Reg := [.x10,.x13,.x14,.x15,.x17]

structure Site (image : Image) (checkPc yes no : Word) : Prop where
  step (s : MachineState) (p q : Word) (n : Nat) (small : n<256) (ip : s.pc=checkPc)
      (rp : s.getReg .x10=p) (rq : s.getReg .x13=q) (rc : s.getReg .x14=.ofNat 64 (n+1))
      (vp : accessValid p 4=true) (vq : accessValid q 4=true) :
    let same := s.getWord32 p=s.getWord32 q
    ∃ t,Steps image s (if same then 7 else 3) (if same then 7 else 3) t ∧
       t.pc=(if same then (if n=0 then yes else checkPc) else no) ∧
       (same → t.getReg .x10=p+4#64 ∧ t.getReg .x13=q+4#64 ∧ t.getReg .x14=.ofNat 64 n) ∧
       RegsPreserved regs s t ∧ ∀ a,t.getMem a=s.getMem a

theorem loop {image : Image} {entry yes no : Word} (site : Site image entry yes no) (s : MachineState) (p q : Word)
    (n : Nat) (size : n≤256) (pc : s.pc=if n=0 then yes else entry)
    (pro : s.getReg .x10=p) (refp : s.getReg .x13=q) (cnt : s.getReg .x14=.ofNat 64 n)
    (pa : p.toNat%4=0) (qa : q.toNat%4=0) (pr : p.toNat+4*n≤MEMORY_BYTES) (qr : q.toNat+4*n≤MEMORY_BYTES) :
    ∃ k t,Steps image s k k t ∧ k≤7*n ∧ t.pc=(if words s p n=words s q n then yes else no) ∧
       RegsPreserved regs s t ∧ ∀ a,t.getMem a=s.getMem a :=by
  induction n generalizing s p q with
  | zero=>exact ⟨0,s,Steps.refl _,le_rfl,pc,RegsPreserved.refl regs s,fun _=>rfl⟩
  | succ n ih=>
    have pp : p.toNat+4*(n+1)≤16777216:=pr
    have qq : q.toNat+4*(n+1)≤16777216:=qr
    have inc (w : Word) (room : w.toNat+4≤16777216) : (w+4#64).toNat=w.toNat+4 :=by
      simp only [BitVec.toNat_add];change (w.toNat+4)%2^64=_;omega
    obtain ⟨u,first,whereTo,progress,frame,mem⟩:=site.step s p q n (by omega) pc pro refp cnt
      (accessValid_of_nat _ _ (by change _≤16777216;omega) pa)
      (accessValid_of_nat _ _ (by change _≤16777216;omega) qa)
    by_cases h : s.getWord32 p=s.getWord32 q
    · simp only [h,if_true] at first whereTo
      obtain ⟨up,uq,uc⟩:=progress h
      have pn:=inc p (by omega);have qn:=inc q (by omega)
      obtain ⟨k,t,run,bound,done,rf,untouched⟩:=ih u (p+4#64) (q+4#64) (by omega) whereTo up uq uc
          (by omega) (by omega) (by change _≤16777216;omega) (by change _≤16777216;omega)
      refine ⟨7+k,t,first.trans run,by omega,?_,fun i hi=>(rf i hi).trans (frame i hi),fun a=>(untouched a).trans (mem a)⟩
      simpa only [words,h,List.cons.injEq,true_and,words_congr s u _ _ mem] using done
    · simp only [h,if_false] at first whereTo
      exact ⟨3,u,first,by omega,by simpa only [words,List.cons.injEq,h,false_and,if_false] using whereTo,frame,mem⟩
#print axioms loop
end ShrincsGolfCandidate.Caps2833.PacketCompare
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCompareKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxHeartbeats 450000

def b1c34Words : List (BitVec 32) := [0x00052783#32]
theorem b1c34At : CodeAt keygenImage 0x1c34#64 b1c34Words :=
  KG.Code.codeAt 781 b1c34Words (by decide) (by decide +kernel)
def b1c34 (s : MachineState) := (s.setReg .x15 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1c34_steps (s : MachineState) (p : s.pc=0x1c34#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps keygenImage s 1 1 (b1c34 s) := by
  have hf : fetch keygenImage s=some (.base (.LW .x15 .x10 0#12)) := (CodeAt.fetch b1c34At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x15 .x10 0#12))=some (.load .w .x15 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl


def b1c38Words : List (BitVec 32) := [0x0006a883#32]
theorem b1c38At : CodeAt keygenImage 0x1c38#64 b1c38Words :=
  KG.Code.codeAt 782 b1c38Words (by decide) (by decide +kernel)
def b1c38 (s : MachineState) := (s.setReg .x17 (LoadKind.read s (s.getReg .x13+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1c38_steps (s : MachineState) (p : s.pc=0x1c38#64) (valid : accessValid (s.getReg .x13+signExtend12 0#12) 4=true) :
    Steps keygenImage s 1 1 (b1c38 s) := by
  have hf : fetch keygenImage s=some (.base (.LW .x17 .x13 0#12)) := (CodeAt.fetch b1c38At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x17 .x13 0#12))=some (.load .w .x17 .x13 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl


def b1c3cWords : List (BitVec 32) := [0x05179263#32]
theorem b1c3cAt : CodeAt keygenImage 0x1c3c#64 b1c3cWords :=
  KG.Code.codeAt 783 b1c3cWords (by decide) (by decide +kernel)
shrincs_block b1c3cSym := symRun {noAlias:=true} b1c3cWords 0x1c3c#64 2
abbrev b1c3c (s : MachineState) := b1c3cSym.res.toState s
theorem b1c3c_steps (s : MachineState) (p : s.pc=0x1c3c#64) (valid : b1c3cSym.res.obligs s) :
    Steps keygenImage s 1 1 (b1c3c s) :=
  symRun_sound b1c3cSym b1c3cAt s p valid


def b1c40Words : List (BitVec 32) := [0x00450513#32,0xfff70713#32,0x00468693#32,0xfe0714e3#32]
theorem b1c40At : CodeAt keygenImage 0x1c40#64 b1c40Words :=
  KG.Code.codeAt 784 b1c40Words (by decide) (by decide +kernel)
shrincs_block b1c40Sym := symRun {noAlias:=true} b1c40Words 0x1c40#64 5
abbrev b1c40 (s : MachineState) := b1c40Sym.res.toState s
theorem b1c40_steps (s : MachineState) (p : s.pc=0x1c40#64) (valid : b1c40Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b1c40 s) :=
  symRun_sound b1c40Sym b1c40At s p valid


end ShrincsGolfCandidate.Caps2833.PacketCompareKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCompareKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketCompare
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem sign_inj (x y : BitVec 32) : x.signExtend 64=y.signExtend 64 ↔ x=y :=by
  constructor
  · intro h
    exact BitVec.eq_of_toInt_eq (((BitVec.toInt_signExtend_of_le (x:=x) (by decide : 32≤64)).symm.trans
      (congrArg BitVec.toInt h)).trans (BitVec.toInt_signExtend_of_le (x:=y) (by decide : 32≤64)))
  · exact congrArg (BitVec.signExtend 64)

private theorem dec_count (n : Nat) : (BitVec.ofNat 64 (n+1))+0xffffffffffffffff#64=BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _

private theorem after_count (v:MachineState) : (b1c40 v).pc=(if v.getReg .x14+0xffffffffffffffff#64 != 0#64 then 0x1c34#64 else 0x1c50#64):=by
  simp only [b1c40,Result.toState_pc,b1c40Sym.res,E.eval,BinOp.eval,CmpOp.eval]
  split <;> rename_i q
  · apply if_pos;exact q
  · apply if_neg;exact q

theorem physical : Site keygenImage 0x1c34#64 0x1c50#64 0x1c80#64 where
  step s p q n small pc rp rq rc vp vq := by
    have p0 : s.getReg .x10+signExtend12 0#12=p := by change s.getReg .x10+0#64=p;rw [rp,BitVec.add_zero]
    have run1:=b1c34_steps s pc (by rw [p0];exact vp)
    let t:=b1c34 s
    have at1 : t.pc=0x1c38#64 := by change s.pc+4#64=_;rw [pc];rfl
    have q0 : t.getReg .x13+signExtend12 0#12=q := by change s.getReg .x13+0#64=q;rw [rq,BitVec.add_zero]
    have run2:=b1c38_steps t at1 (by rw [q0];exact vq)
    let u:=b1c38 t
    have at2 : u.pc=0x1c3c#64 := by change t.pc+4#64=_;rw [at1];rfl
    have run3:=b1c3c_steps u at2 (by trivial)
    let v:=b1c3c u
    have X : u.getReg .x15=(s.getWord32 p).signExtend 64 :=by
      change LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w=_;rw [p0];rfl
    have Y : u.getReg .x17=(s.getWord32 q).signExtend 64 :=by
      change LoadKind.read t (t.getReg .x13+signExtend12 0#12) .w=_;rw [q0];rfl
    have whereV : v.pc=(if s.getWord32 p=s.getWord32 q then 0x1c40#64 else 0x1c80#64) := by
      change (if u.getReg .x15 != u.getReg .x17 then 0x1c80#64 else 0x1c40#64)=_
      rw [X,Y];by_cases same : s.getWord32 p=s.getWord32 q
      · rw [if_pos same,same];simp
      · have d : (s.getWord32 p).signExtend 64 ≠ (s.getWord32 q).signExtend 64 :=fun e=>same ((sign_inj ..).mp e)
        simp [d,same]
    have f1 : RegsPreserved regs s t:= setReg_regsPreserved (rd:=.x15) (by decide) _ _
    have f2 : RegsPreserved regs t u:= setReg_regsPreserved (rd:=.x17) (by decide) _ _
    have f3 : RegsPreserved regs u v:= SymState.regsPreserved (by decide) u _
    have fv : RegsPreserved regs s v:=fun r h=>(f3 r h).trans ((f2 r h).trans (f1 r h))
    by_cases same : s.getWord32 p=s.getWord32 q
    · simp only [same,if_true] at whereV ⊢
      have run4:=b1c40_steps v whereV (by trivial)
      let e:=b1c40 v
      have cr : e.getReg .x14=BitVec.ofNat 64 n := by change s.getReg .x14+0xffffffffffffffff#64=_;rw [rc,dec_count]
      have endPC : e.pc=(if n=0 then 0x1c50#64 else 0x1c34#64) :=by
        rw [show e.pc=_ from after_count v,show v.getReg .x14=s.getReg .x14 from rfl,rc,dec_count];by_cases z : n=0
        · subst n;rfl
        · have nz : BitVec.ofNat 64 n≠0#64 :=by intro h;have o:=congrArg BitVec.toNat h;change n%2^64=0 at o;omega
          simp [nz,z]
      have f4 : RegsPreserved regs v e:=SymState.regsPreserved (by decide) v _
      exact ⟨e,((run1.trans run2).trans run3).trans run4,endPC,fun _=>⟨congrArg (·+4#64) rp,congrArg (·+4#64) rq,cr⟩,fun r h=>(f4 r h).trans (fv r h),fun _=>rfl⟩
    · simp only [same,if_false] at whereV ⊢
      exact ⟨v,(run1.trans run2).trans run3,whereV,fun h=>False.elim h,fv,fun _=>rfl⟩
#print axioms physical
end ShrincsGolfCandidate.Caps2833.PacketCompareKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCompareSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxHeartbeats 450000

def b1c34Words : List (BitVec 32) := [0x00052783#32]
theorem b1c34At : CodeAt signImage 0x3ff4#64 b1c34Words :=
  Signer.Code.codeAt 3069 b1c34Words (by decide) (by decide +kernel)
def b1c34 (s : MachineState) := (s.setReg .x15 (LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1c34_steps (s : MachineState) (p : s.pc=0x3ff4#64) (valid : accessValid (s.getReg .x10+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1c34 s) := by
  have hf : fetch signImage s=some (.base (.LW .x15 .x10 0#12)) := (CodeAt.fetch b1c34At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x15 .x10 0#12))=some (.load .w .x15 .x10 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl


def b1c38Words : List (BitVec 32) := [0x0006a883#32]
theorem b1c38At : CodeAt signImage 0x3ff8#64 b1c38Words :=
  Signer.Code.codeAt 3070 b1c38Words (by decide) (by decide +kernel)
def b1c38 (s : MachineState) := (s.setReg .x17 (LoadKind.read s (s.getReg .x13+signExtend12 0#12) .w)).setPC (s.pc+4)
theorem b1c38_steps (s : MachineState) (p : s.pc=0x3ff8#64) (valid : accessValid (s.getReg .x13+signExtend12 0#12) 4=true) :
    Steps signImage s 1 1 (b1c38 s) := by
  have hf : fetch signImage s=some (.base (.LW .x17 .x13 0#12)) := (CodeAt.fetch b1c38At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LW .x17 .x13 0#12))=some (.load .w .x17 .x13 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl


def b1c3cWords : List (BitVec 32) := [0x05179263#32]
theorem b1c3cAt : CodeAt signImage 0x3ffc#64 b1c3cWords :=
  Signer.Code.codeAt 3071 b1c3cWords (by decide) (by decide +kernel)
shrincs_block b1c3cSym := symRun {noAlias:=true} b1c3cWords 0x3ffc#64 2
abbrev b1c3c (s : MachineState) := b1c3cSym.res.toState s
theorem b1c3c_steps (s : MachineState) (p : s.pc=0x3ffc#64) (valid : b1c3cSym.res.obligs s) :
    Steps signImage s 1 1 (b1c3c s) :=
  symRun_sound b1c3cSym b1c3cAt s p valid


def b1c40Words : List (BitVec 32) := [0x00450513#32,0xfff70713#32,0x00468693#32,0xfe0714e3#32]
theorem b1c40At : CodeAt signImage 0x4000#64 b1c40Words :=
  Signer.Code.codeAt 3072 b1c40Words (by decide) (by decide +kernel)
shrincs_block b1c40Sym := symRun {noAlias:=true} b1c40Words 0x4000#64 5
abbrev b1c40 (s : MachineState) := b1c40Sym.res.toState s
theorem b1c40_steps (s : MachineState) (p : s.pc=0x4000#64) (valid : b1c40Sym.res.obligs s) :
    Steps signImage s 4 4 (b1c40 s) :=
  symRun_sound b1c40Sym b1c40At s p valid


end ShrincsGolfCandidate.Caps2833.PacketCompareSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketCompareSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketCompare
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem sign_inj (x y : BitVec 32) : x.signExtend 64=y.signExtend 64 ↔ x=y :=by
  constructor
  · intro h
    exact BitVec.eq_of_toInt_eq (((BitVec.toInt_signExtend_of_le (x:=x) (by decide : 32≤64)).symm.trans
      (congrArg BitVec.toInt h)).trans (BitVec.toInt_signExtend_of_le (x:=y) (by decide : 32≤64)))
  · exact congrArg (BitVec.signExtend 64)

private theorem dec_count (n : Nat) : (BitVec.ofNat 64 (n+1))+0xffffffffffffffff#64=BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _

private theorem after_count (v:MachineState) : (b1c40 v).pc=(if v.getReg .x14+0xffffffffffffffff#64 != 0#64 then 0x3ff4#64 else 0x4010#64):=by
  simp only [b1c40,Result.toState_pc,b1c40Sym.res,E.eval,BinOp.eval,CmpOp.eval]
  split <;> rename_i q
  · apply if_pos;exact q
  · apply if_neg;exact q

theorem physical : Site signImage 0x3ff4#64 0x4010#64 0x4040#64 where
  step s p q n small pc rp rq rc vp vq := by
    have p0 : s.getReg .x10+signExtend12 0#12=p := by change s.getReg .x10+0#64=p;rw [rp,BitVec.add_zero]
    have run1:=b1c34_steps s pc (by rw [p0];exact vp)
    let t:=b1c34 s
    have at1 : t.pc=0x3ff8#64 := by change s.pc+4#64=_;rw [pc];rfl
    have q0 : t.getReg .x13+signExtend12 0#12=q := by change s.getReg .x13+0#64=q;rw [rq,BitVec.add_zero]
    have run2:=b1c38_steps t at1 (by rw [q0];exact vq)
    let u:=b1c38 t
    have at2 : u.pc=0x3ffc#64 := by change t.pc+4#64=_;rw [at1];rfl
    have run3:=b1c3c_steps u at2 (by trivial)
    let v:=b1c3c u
    have X : u.getReg .x15=(s.getWord32 p).signExtend 64 :=by
      change LoadKind.read s (s.getReg .x10+signExtend12 0#12) .w=_;rw [p0];rfl
    have Y : u.getReg .x17=(s.getWord32 q).signExtend 64 :=by
      change LoadKind.read t (t.getReg .x13+signExtend12 0#12) .w=_;rw [q0];rfl
    have whereV : v.pc=(if s.getWord32 p=s.getWord32 q then 0x4000#64 else 0x4040#64) := by
      change (if u.getReg .x15 != u.getReg .x17 then 0x4040#64 else 0x4000#64)=_
      rw [X,Y];by_cases same : s.getWord32 p=s.getWord32 q
      · rw [if_pos same,same];simp
      · have d : (s.getWord32 p).signExtend 64 ≠ (s.getWord32 q).signExtend 64 :=fun e=>same ((sign_inj ..).mp e)
        simp [d,same]
    have f1 : RegsPreserved regs s t:= setReg_regsPreserved (rd:=.x15) (by decide) _ _
    have f2 : RegsPreserved regs t u:= setReg_regsPreserved (rd:=.x17) (by decide) _ _
    have f3 : RegsPreserved regs u v:= SymState.regsPreserved (by decide) u _
    have fv : RegsPreserved regs s v:=fun r h=>(f3 r h).trans ((f2 r h).trans (f1 r h))
    by_cases same : s.getWord32 p=s.getWord32 q
    · simp only [same,if_true] at whereV ⊢
      have run4:=b1c40_steps v whereV (by trivial)
      let e:=b1c40 v
      have cr : e.getReg .x14=BitVec.ofNat 64 n := by change s.getReg .x14+0xffffffffffffffff#64=_;rw [rc,dec_count]
      have endPC : e.pc=(if n=0 then 0x4010#64 else 0x3ff4#64) :=by
        rw [show e.pc=_ from after_count v,show v.getReg .x14=s.getReg .x14 from rfl,rc,dec_count];by_cases z : n=0
        · subst n;rfl
        · have nz : BitVec.ofNat 64 n≠0#64 :=by intro h;have o:=congrArg BitVec.toNat h;change n%2^64=0 at o;omega
          simp [nz,z]
      have f4 : RegsPreserved regs v e:=SymState.regsPreserved (by decide) v _
      exact ⟨e,((run1.trans run2).trans run3).trans run4,endPC,fun _=>⟨congrArg (·+4#64) rp,congrArg (·+4#64) rq,cr⟩,fun r h=>(f4 r h).trans (fv r h),fun _=>rfl⟩
    · simp only [same,if_false] at whereV ⊢
      exact ⟨v,(run1.trans run2).trans run3,whereV,fun h=>False.elim h,fv,fun _=>rfl⟩
#print axioms physical
end ShrincsGolfCandidate.Caps2833.PacketCompareSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketNineKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
def b1c04Words : List (BitVec 32) := [0x04790b13#32, 0x048b7b13#32, 0x012adab3#32, 0xe9db1ce3#32]
theorem b1c04At : CodeAt keygenImage 0x1c04#64 b1c04Words := KG.Code.codeAt 769 b1c04Words (by decide) (by decide +kernel)
shrincs_block b1c04Sym := symRun {noAlias:=true} b1c04Words 0x1c04#64 5
abbrev b1c04 (s : MachineState) := b1c04Sym.res.toState s
theorem b1c04_steps (s : MachineState) (p : s.pc=0x1c04#64) : Steps keygenImage s 4 4 (b1c04 s) :=
  symRun_sound b1c04Sym b1c04At s p (by trivial)

def b1c14Words : List (BitVec 32) := [0x01428a33#32]
theorem b1c14At : CodeAt keygenImage 0x1c14#64 b1c14Words :=
  KG.Code.codeAt 773 b1c14Words (by decide) (by decide +kernel)
shrincs_block b1c14Sym := symRun {noAlias:=true} b1c14Words 0x1c14#64 2
abbrev b1c14 (s : MachineState) := b1c14Sym.res.toState s
theorem b1c14_steps (s : MachineState) (p : s.pc=0x1c14#64) (valid : b1c14Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1c14 s) :=
  symRun_sound b1c14Sym b1c14At s p valid


def b1c18Words : List (BitVec 32) := [0x000a4a03#32]
theorem b1c18At : CodeAt keygenImage 0x1c18#64 b1c18Words :=
  KG.Code.codeAt 774 b1c18Words (by decide) (by decide +kernel)
def b1c18 (s : MachineState) := (s.setReg .x20 (LoadKind.read s (s.getReg .x20+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b1c18_steps (s : MachineState) (p : s.pc=0x1c18#64) (valid : accessValid (s.getReg .x20+signExtend12 0#12) 1=true) :
    Steps keygenImage s 1 1 (b1c18 s) := by
  have hf : fetch keygenImage s=some (.base (.LBU .x20 .x20 0#12)) := (CodeAt.fetch b1c18At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x20 .x20 0#12))=some (.load .bu .x20 .x20 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl


def b1c1cWords : List (BitVec 32) := [0x41200b3b#32,0x016a1a33#32,0x015a6ab3#32,0xe81ff06f#32]
theorem b1c1cAt : CodeAt keygenImage 0x1c1c#64 b1c1cWords :=
  KG.Code.codeAt 775 b1c1cWords (by decide) (by decide +kernel)
shrincs_block b1c1cSym := symRun {noAlias:=true} b1c1cWords 0x1c1c#64 5
abbrev b1c1c (s : MachineState) := b1c1cSym.res.toState s
theorem b1c1c_steps (s : MachineState) (p : s.pc=0x1c1c#64) (valid : b1c1cSym.res.obligs s) :
    Steps keygenImage s 4 4 (b1c1c s) :=
  symRun_sound b1c1cSym b1c1cAt s p valid

end ShrincsGolfCandidate.Caps2833.PacketNineKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketNineKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketNineFacts
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x20,.x21,.x22]

theorem run (s : MachineState) (pc : s.pc=0x1c04#64) (shift : Fin 8) (off : s.getReg .x18=BitVec.ofNat 64 shift.val)
    (test : s.getReg .x29=72#64) (extra : Word) (ptr : s.getReg .x5+s.getReg .x20=extra)
    (valid : accessValid extra 1=true) :
 ∃ t,Steps keygenImage s (if shift.val=0 then 4 else 10) (if shift.val=0 then 4 else 10) t ∧ t.pc=0x1aa8#64 ∧
   t.getReg .x21= (if shift.val=0 then s.getReg .x21 else
       ((s.getByte extra).zeroExtend 64 <<< (64-shift.val)) ||| (s.getReg .x21 >>> shift.val)) ∧
   RegsPreserved regs s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let a:=b1c04 s
  have act:=b1c04_steps s pc
  have target : a.pc=(if shift.val=0 then 0x1aa8#64 else 0x1c14#64) :=by
    change (if (((s.getReg .x18+71#64) &&& 72#64) != s.getReg .x29) then 0x1aa8#64 else 0x1c14#64)=_
    rw [off,test,mask];by_cases z:shift.val=0 <;> simp [z]
  have low : a.getReg .x21=s.getReg .x21 >>> shift.val :=by
    change s.getReg .x21 >>> ((s.getReg .x18).toNat%64)=_;rw [off,shiftR]
  have fr0 : RegsPreserved regs s a:=SymState.regsPreserved (by decide) s _
  by_cases z:shift.val=0
  · simp only [if_pos z] at target ⊢
    exact ⟨a,act,target,by simpa only [z,BitVec.ushiftRight_zero] using low,fr0,fun _=>rfl⟩
  · simp only [if_neg z] at target ⊢
    let b:=b1c14 a
    have read:=b1c14_steps a target (by trivial)
    have addr : b.getReg .x20+signExtend12 0#12=extra :=by
      change (s.getReg .x5+s.getReg .x20)+0#64=_;rw [BitVec.add_zero,ptr]
    have av : accessValid (b.getReg .x20+signExtend12 0#12) 1=true:=by rw [addr];exact valid
    let c:=b1c18 b
    have fetch:=b1c18_steps b rfl av
    have cv : c.getReg .x20=(s.getByte extra).zeroExtend 64 :=by
      change (s.getByte ((s.getReg .x5+s.getReg .x20)+0#64)).zeroExtend 64=_;rw [BitVec.add_zero,ptr]
    have cp : c.pc=0x1c1c#64:=rfl
    let t:=b1c1c c
    have done:=b1c1c_steps c cp (by trivial)
    have ans : t.getReg .x21=((s.getByte extra).zeroExtend 64 <<< (64-shift.val)) ||| (s.getReg .x21 >>> shift.val) :=by
      change ((c.getReg .x20 <<< (((0#32-(c.getReg .x18).truncate 32).signExtend 64).toNat%64)) ||| c.getReg .x21)=_
      rw [cv,show c.getReg .x18=BitVec.ofNat 64 shift.val from off,shiftL shift z,show c.getReg .x21=s.getReg .x21 >>> shift.val from low]
    have fr1 : RegsPreserved regs a b:=SymState.regsPreserved (by decide) a _
    have fr2 : RegsPreserved regs b c:=setReg_regsPreserved (rd:=.x20) (by decide) _ _
    have fr3 : RegsPreserved regs c t:=SymState.regsPreserved (by decide) c _
    exact ⟨t,((act.trans read).trans fetch).trans done,rfl,ans,fun i h=>(fr3 i h).trans ((fr2 i h).trans ((fr1 i h).trans (fr0 i h))),fun _=>rfl⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.PacketNineKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketNineSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 260000
def b1c04Words : List (BitVec 32) := [0x04790b13#32, 0x048b7b13#32, 0x012adab3#32, 0xe9db1ce3#32]
theorem b1c04At : CodeAt signImage 0x3fc4#64 b1c04Words := Signer.Code.codeAt 3057 b1c04Words (by decide) (by decide +kernel)
shrincs_block b1c04Sym := symRun {noAlias:=true} b1c04Words 0x3fc4#64 5
abbrev b1c04 (s : MachineState) := b1c04Sym.res.toState s
theorem b1c04_steps (s : MachineState) (p : s.pc=0x3fc4#64) : Steps signImage s 4 4 (b1c04 s) :=
  symRun_sound b1c04Sym b1c04At s p (by trivial)

def b1c14Words : List (BitVec 32) := [0x01428a33#32]
theorem b1c14At : CodeAt signImage 0x3fd4#64 b1c14Words :=
  Signer.Code.codeAt 3061 b1c14Words (by decide) (by decide +kernel)
shrincs_block b1c14Sym := symRun {noAlias:=true} b1c14Words 0x3fd4#64 2
abbrev b1c14 (s : MachineState) := b1c14Sym.res.toState s
theorem b1c14_steps (s : MachineState) (p : s.pc=0x3fd4#64) (valid : b1c14Sym.res.obligs s) :
    Steps signImage s 1 1 (b1c14 s) :=
  symRun_sound b1c14Sym b1c14At s p valid


def b1c18Words : List (BitVec 32) := [0x000a4a03#32]
theorem b1c18At : CodeAt signImage 0x3fd8#64 b1c18Words :=
  Signer.Code.codeAt 3062 b1c18Words (by decide) (by decide +kernel)
def b1c18 (s : MachineState) := (s.setReg .x20 (LoadKind.read s (s.getReg .x20+signExtend12 0#12) .bu)).setPC (s.pc+4)
theorem b1c18_steps (s : MachineState) (p : s.pc=0x3fd8#64) (valid : accessValid (s.getReg .x20+signExtend12 0#12) 1=true) :
    Steps signImage s 1 1 (b1c18 s) := by
  have hf : fetch signImage s=some (.base (.LBU .x20 .x20 0#12)) := (CodeAt.fetch b1c18At s p).trans rfl
  refine Steps.step hf ?_ (.refl _)
  rw [classify_sound (show classify (.base (.LBU .x20 .x20 0#12))=some (.load .bu .x20 .x20 (signExtend12 0#12)) from rfl)]
  simp only [Micro.exec,LoadKind.width,valid,if_true]
  rfl


def b1c1cWords : List (BitVec 32) := [0x41200b3b#32,0x016a1a33#32,0x015a6ab3#32,0xe81ff06f#32]
theorem b1c1cAt : CodeAt signImage 0x3fdc#64 b1c1cWords :=
  Signer.Code.codeAt 3063 b1c1cWords (by decide) (by decide +kernel)
shrincs_block b1c1cSym := symRun {noAlias:=true} b1c1cWords 0x3fdc#64 5
abbrev b1c1c (s : MachineState) := b1c1cSym.res.toState s
theorem b1c1c_steps (s : MachineState) (p : s.pc=0x3fdc#64) (valid : b1c1cSym.res.obligs s) :
    Steps signImage s 4 4 (b1c1c s) :=
  symRun_sound b1c1cSym b1c1cAt s p valid

end ShrincsGolfCandidate.Caps2833.PacketNineSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketNineSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketNineFacts
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
abbrev regs : List Reg := [.x20,.x21,.x22]

theorem run (s : MachineState) (pc : s.pc=0x3fc4#64) (shift : Fin 8) (off : s.getReg .x18=BitVec.ofNat 64 shift.val)
    (test : s.getReg .x29=72#64) (extra : Word) (ptr : s.getReg .x5+s.getReg .x20=extra)
    (valid : accessValid extra 1=true) :
 ∃ t,Steps signImage s (if shift.val=0 then 4 else 10) (if shift.val=0 then 4 else 10) t ∧ t.pc=0x3e68#64 ∧
   t.getReg .x21= (if shift.val=0 then s.getReg .x21 else
       ((s.getByte extra).zeroExtend 64 <<< (64-shift.val)) ||| (s.getReg .x21 >>> shift.val)) ∧
   RegsPreserved regs s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let a:=b1c04 s
  have act:=b1c04_steps s pc
  have target : a.pc=(if shift.val=0 then 0x3e68#64 else 0x3fd4#64) :=by
    change (if (((s.getReg .x18+71#64) &&& 72#64) != s.getReg .x29) then 0x3e68#64 else 0x3fd4#64)=_
    rw [off,test,mask];by_cases z:shift.val=0 <;> simp [z]
  have low : a.getReg .x21=s.getReg .x21 >>> shift.val :=by
    change s.getReg .x21 >>> ((s.getReg .x18).toNat%64)=_;rw [off,shiftR]
  have fr0 : RegsPreserved regs s a:=SymState.regsPreserved (by decide) s _
  by_cases z:shift.val=0
  · simp only [if_pos z] at target ⊢
    exact ⟨a,act,target,by simpa only [z,BitVec.ushiftRight_zero] using low,fr0,fun _=>rfl⟩
  · simp only [if_neg z] at target ⊢
    let b:=b1c14 a
    have read:=b1c14_steps a target (by trivial)
    have addr : b.getReg .x20+signExtend12 0#12=extra :=by
      change (s.getReg .x5+s.getReg .x20)+0#64=_;rw [BitVec.add_zero,ptr]
    have av : accessValid (b.getReg .x20+signExtend12 0#12) 1=true:=by rw [addr];exact valid
    let c:=b1c18 b
    have fetch:=b1c18_steps b rfl av
    have cv : c.getReg .x20=(s.getByte extra).zeroExtend 64 :=by
      change (s.getByte ((s.getReg .x5+s.getReg .x20)+0#64)).zeroExtend 64=_;rw [BitVec.add_zero,ptr]
    have cp : c.pc=0x3fdc#64:=rfl
    let t:=b1c1c c
    have done:=b1c1c_steps c cp (by trivial)
    have ans : t.getReg .x21=((s.getByte extra).zeroExtend 64 <<< (64-shift.val)) ||| (s.getReg .x21 >>> shift.val) :=by
      change ((c.getReg .x20 <<< (((0#32-(c.getReg .x18).truncate 32).signExtend 64).toNat%64)) ||| c.getReg .x21)=_
      rw [cv,show c.getReg .x18=BitVec.ofNat 64 shift.val from off,shiftL shift z,show c.getReg .x21=s.getReg .x21 >>> shift.val from low]
    have fr1 : RegsPreserved regs a b:=SymState.regsPreserved (by decide) a _
    have fr2 : RegsPreserved regs b c:=setReg_regsPreserved (rd:=.x20) (by decide) _ _
    have fr3 : RegsPreserved regs c t:=SymState.regsPreserved (by decide) c _
    exact ⟨t,((act.trans read).trans fetch).trans done,rfl,ans,fun i h=>(fr3 i h).trans ((fr2 i h).trans ((fr1 i h).trans (fr0 i h))),fun _=>rfl⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.PacketNineSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192

theorem validWord (base : Word) (n : Nat) (align : base.toNat%4=0) (room : base.toNat+4*n+4≤MEMORY_BYTES) :
    accessValid (addr base n) 4=true :=by
  change _≤16777216 at room
  have ha:=addr_nat base n (by omega)
  apply accessValid_of_nat
  · change _≤16777216;omega
  · omega

theorem decOffset (n : Nat) : BitVec.ofNat 64 (4*(n+1)) - 4=BitVec.ofNat 64 (4*n) :=by
  rw [show 4*(n+1)=4*n+4 by omega,BitVec.ofNat_add]
  exact add_sub_cancel_right _ _


def represented (s : MachineState) (base : Word) (n : Nat) : Nat :=
  (s.getReg .x9).toNat*limbBase+(s.getWord32 (addr base (n+1))).toNat

theorem step {image : Image} {B : Word} (hc : CodeAt image B PacketLimb.limbCode)
    (hb : CodeAt image (B+40#64) [0xfc099ce3#32]) (base : Word) (align : base.toNat%4=0)
    (n : Nat) (s : MachineState) (hp : s.pc = B) (regBase : s.getReg .x7=base)
    (regOff : s.getReg .x19=.ofNat 64 (4*(n+1))) (carry : (s.getReg .x9).toNat < radix)
    (mag : s.getReg .x30=.ofNat 64 magic) (neg : s.getReg .x8=.ofInt 64 (-36079))
    (range : base.toNat+4*(n+1)+4≤MEMORY_BYTES) :
    ∃ t,Steps image s 11 17 t ∧ t.pc=bound B n ∧ t.getReg .x19=.ofNat 64 (4*n) ∧
       (t.getReg .x9).toNat=represented s base n%radix ∧ RegsPreserved clob s t ∧
       reads t base n=reads s base n ∧
       ∀ a,t.getMem a=(s.setWord32 (addr base (n+1)) (.ofNat 32 (represented s base n/radix))).getMem a :=by
    have boundNat : base.toNat+4*(n+1)<2^64 := by change _ ≤ 16777216 at range;omega
    have ea : s.getReg .x7+s.getReg .x19=addr base (n+1) := by rw [regBase,regOff];rfl
    have va : accessValid (s.getReg .x7+s.getReg .x19) 4=true := by
      rw [ea];exact validWord base (n+1) align range
    obtain ⟨u,body,up,rem,quo,off,mem,frame⟩ := PacketLimb.run hc s hp carry mag neg va
    rw [ea] at rem quo mem
    let v := (s.getReg .x9).toNat*limbBase+(s.getWord32 (addr base (n+1))).toNat
    change (u.getReg .x9).toNat = v%radix at rem
    let quotient := v/radix
    change ∀ a,u.getMem a=(s.setWord32 (addr base (n+1)) (.ofNat 32 quotient)).getMem a at mem
    have un : u.getReg .x19=.ofNat 64 (4*n) := by
      rw [off,regOff];exact decOffset n
    let u' := u.setPC (bound B n)
    have br := branch hb u up n (by omega) un
    have same : RegsPreserved clob s u' := fun r hr => frame r hr
    have postOff : u'.getReg .x19=.ofNat 64 (4*n) := un
    have u9 : (u'.getReg .x9).toNat=v%radix := rem
    have uid : reads u' base n=reads s base n := by
      rw [reads_congr (s.setWord32 (addr base (n+1)) (.ofNat 32 quotient)) u' base n mem,
        reads_below _ _ _ _ _ align (by omega) boundNat]
    exact ⟨u',body.trans br,rfl,postOff,u9,same,uid,mem⟩

#print axioms step
end ShrincsGolfCandidate.Caps2833.PacketPass
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory PacketLongDiv
set_option autoImplicit false
set_option maxHeartbeats 260000

def result (s : MachineState) (p : Word) (n : Nat) :=pass (reads s p n) (s.getReg .x9).toNat

theorem suffix (s t : MachineState) (p : Word) (n : Nat)
    (tail : reads t p n=reads s p n) (carry : (t.getReg .x9).toNat=represented s p n%radix) :
    result s p (n+1)=((represented s p n/radix)::(result t p n).1,(result t p n).2) :=by
  simp only [result,reads,tail,carry,represented]
  rfl

theorem suffix_length (u : MachineState) (p : Word) (n : Nat) : (result u p n).1.length=n :=
  (pass_length _ _).trans (reads_length _ _ _)

theorem memory_join (s u t : MachineState) (p : Word) (n : Nat)
    (top : ∀ a,u.getMem a=(s.setWord32 (addr p (n+1)) (.ofNat 32 (represented s p n/radix))).getMem a)
    (rest : ∀ a,t.getMem a=(writes u p (result u p n).1).getMem a)
    (tail : reads u p n=reads s p n) (carry : (u.getReg .x9).toNat=represented s p n%radix) :
    ∀ a,t.getMem a=(writes s p (result s p (n+1)).1).getMem a :=by
  intro a
  rw [suffix s u p n tail carry]
  simp only [writes,suffix_length]
  exact (rest a).trans (writes_congr _ u p _ top a)

structure Outcome (image : Image) (ip : Word) (s t : MachineState) (p : Word) (n : Nat) : Prop where
  run : Steps image s (11*n) (17*n) t
  pc : t.pc=ip+44#64
  off : t.getReg .x19=0
  final : (t.getReg .x9).toNat=(result s p n).2
  frame : RegsPreserved clob s t
  mem (a : Word) : t.getMem a=(writes s p (result s p n).1).getMem a

theorem Outcome.prepend {image : Image} {ip p : Word} {s u t : MachineState} {n : Nat}
    (first : Steps image s 11 17 u) (same : RegsPreserved clob s u)
    (tail : reads u p n=reads s p n) (carry : (u.getReg .x9).toNat=represented s p n%radix)
    (top : ∀ a,u.getMem a=(s.setWord32 (addr p (n+1)) (.ofNat 32 (represented s p n/radix))).getMem a)
    (late : Outcome image ip u t p n) : Outcome image ip s t p (n+1) :=by
  refine ⟨(first.trans late.run).of_eq (by omega) (by omega),late.pc,late.off,?_,?_,memory_join s u t p n top late.mem tail carry⟩
  · rw [suffix s u p n tail carry];exact late.final
  · intro j h;exact (late.frame j h).trans (same j h)
#print axioms Outcome.prepend
end ShrincsGolfCandidate.Caps2833.PacketPass
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketMemory PacketModel
set_option autoImplicit false
set_option maxHeartbeats 260000
-- Separate the state-transition induction from all list arithmetic and memory substitutions.
theorem traverse {image : Image} {B : Word} (hc : CodeAt image B PacketLimb.limbCode)
  (hb : CodeAt image (B+40#64) [0xfc099ce3#32]) (base : Word) (align : base.toNat%4=0) (n : Nat) (s : MachineState)
  (hp : s.pc=bound B n) (regBase : s.getReg .x7=base) (off : s.getReg .x19=BitVec.ofNat 64 (4*n))
  (carry : (s.getReg .x9).toNat<radix) (mag : s.getReg .x30=.ofNat 64 magic)
  (neg : s.getReg .x8=.ofInt 64 (-36079)) (room : base.toNat+4*n+4≤MEMORY_BYTES) :
  ∃ t,Outcome image B s t base n :=by
  induction n generalizing s with
  | zero=>exact ⟨s,Steps.refl _,hp,off,rfl,RegsPreserved.refl clob s,fun _=>rfl⟩
  | succ n ih=>
    have fromPc : s.pc=B :=by simpa only [bound,Nat.succ_ne_zero,if_false] using hp
    obtain ⟨u,first,pos,io,rem,fr,st,mt⟩:=step hc hb base align n s fromPc regBase off carry mag neg room
    have haveCarry : (u.getReg .x9).toNat<radix:=by rw [rem];exact Nat.mod_lt _ (by decide)
    obtain ⟨t,back⟩:=ih u pos ((fr .x7 (by decide)).trans regBase) io haveCarry ((fr .x30 (by decide)).trans mag)
      ((fr .x8 (by decide)).trans neg) (by omega)
    exact ⟨t,back.prepend first fr st rem mt⟩
#print axioms traverse
end ShrincsGolfCandidate.Caps2833.PacketPass
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketModel PacketMemory
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192

theorem loop {image : Image} {B : Word} (hc : CodeAt image B PacketLimb.limbCode)
    (hb : CodeAt image (B+40#64) [0xfc099ce3#32]) (base : Word) (align : base.toNat%4=0)
    (n : Nat) (s : MachineState) (hp : s.pc = bound B n) (regBase : s.getReg .x7=base)
    (regOff : s.getReg .x19=.ofNat 64 (4*n)) (carry : (s.getReg .x9).toNat < radix)
    (mag : s.getReg .x30=.ofNat 64 magic) (neg : s.getReg .x8=.ofInt 64 (-36079))
    (range : base.toNat+4*n+4≤MEMORY_BYTES) :
    let qr := PacketLongDiv.pass (reads s base n) (s.getReg .x9).toNat
    ∃ t, Steps image s (11*n) (17*n) t ∧ t.pc=B+44#64 ∧ t.getReg .x19=0 ∧
      (t.getReg .x9).toNat=qr.2 ∧ RegsPreserved clob s t ∧
      ∀ a,t.getMem a=(writes s base qr.1).getMem a := by
  obtain ⟨t,done⟩:=traverse hc hb base align n s hp regBase regOff carry mag neg range
  exact ⟨t,done.run,done.pc,done.off,done.final,done.frame,done.mem⟩

#print axioms loop
end ShrincsGolfCandidate.Caps2833.PacketPass
end
