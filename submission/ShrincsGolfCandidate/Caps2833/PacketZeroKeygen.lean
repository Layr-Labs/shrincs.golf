import ShrincsGolfCandidate.Caps2833.PacketTrim
import ShrincsGolfCandidate.Caps2833.Signer.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.F5_2871.Machine.Base

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.PacketZeroKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketZero
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192

theorem physical : Site keygenImage 0x1c68#64 where
  one s p ip out a0 a1 a2 :=by
    have ok : b1c68Sym.res.obligs s :=by
      simp [Result.obligs,b1c68Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,out,a0,a1,a2]
    let t:=b1c68 s
    have run:=b1c68_steps s ip ok
    have endPc : t.pc=(if p+24#64=s.getReg .x10 then 0x1c68#64+20#64 else 0x1c68#64) := by
      change (if s.getReg .x12+24#64 !=s.getReg .x10 then 0x1c68#64 else 0x1c7c#64)=_
      rw [out];by_cases e : p+24#64=s.getReg .x10 <;> simp [e]
    have f : RegsPreserved regs s t:=SymState.regsPreserved (by decide) s _
    exact ⟨t,run,endPc,congrArg (·+24#64) out,f,fun x=>by
      change memEval s b1c68Sym.res.st.mem x=(triple s p).getMem x
      simp only [b1c68Sym.res,memEval,Addr.eval,E.eval,out,BitVec.add_zero]
      by_cases h0 : x=p <;> by_cases h1 : x=p+8#64 <;> by_cases h2 : x=p+16#64 <;>
        simp [triple,h0,h1,h2]⟩
#print axioms physical
end ShrincsGolfCandidate.Caps2833.PacketZeroKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketVerdictKeygen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev regs : List Reg := [.x10,.x12,.x13]

theorem length (s : MachineState) (n b : Nat) (small : n≤256) (width : b≤256)
    (pc : s.pc=0x1c2c#64) (active : s.getReg .x15=BitVec.ofNat 64 n) (target : s.getReg .x14=BitVec.ofNat 64 b) :
    ∃ k t,Steps keygenImage s k k t ∧ k≤2 ∧ t.pc=(if n=b then 0x1c34#64 else 0x1c80#64) ∧
        (n=b→t.getReg .x10=s.getReg .x2+16#64) ∧ RegsPreserved [.x10] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let a:=b1c2c s
  have act:=b1c2c_steps s pc (by trivial)
  by_cases eq:n=b
  · have same : s.getReg .x15=s.getReg .x14:=by rw [active,target,eq]
    have pos : a.pc=0x1c30#64 :=by change (if s.getReg .x15 != s.getReg .x14 then 0x1c80#64 else 0x1c30#64)=_;simp [same]
    let t:=b1c30 a
    have r0 : RegsPreserved [.x10] s a:=SymState.regsPreserved (by decide) s _
    have r1 : RegsPreserved [.x10] a t:=SymState.regsPreserved (by decide) a _
    exact ⟨2,t,act.trans (b1c30_steps a pos (by trivial)),by decide,by rw [if_pos eq];rfl,
      fun _=>rfl,fun x h=>(r1 x h).trans (r0 x h),fun _=>rfl⟩
  · have diff : s.getReg .x15≠s.getReg .x14:=by
      rw [active,target];intro e;have f:=congrArg BitVec.toNat e;change n%2^64=b%2^64 at f;omega
    have pos : a.pc=0x1c80#64 :=by change (if s.getReg .x15 != s.getReg .x14 then 0x1c80#64 else 0x1c30#64)=_;simp [diff]
    exact ⟨1,a,act,by decide,by rwa [if_neg eq],fun h=>(eq h).elim,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

theorem success (s : MachineState) (pc : s.pc=0x1c80#64) :
    ∃ t,Steps keygenImage s 1 1 t ∧ t.pc=0x1c84#64 ∧ t.getReg .x13=0 ∧ RegsPreserved regs s t ∧ ∀ x,t.getMem x=s.getMem x :=
  ⟨_,b1c80_steps s pc (by trivial),rfl,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

private theorem stopAddress (a : MachineState) : (b1c58 a).getReg .x10 = a.getReg .x12+BinOp.eval .mulhu (a.getReg .x16) 0x1800000000#64:=rfl

theorem fallback (s : MachineState) (g : Nat) (p : Word) (positive : 0<g) (limit : g≤512)
    (pc : s.pc=0x1c50#64) (count : s.getReg .x11=BitVec.ofNat 64 g) (outReg : s.getReg .x12=p)
    (wide : s.getReg .x16=BitVec.ofNat 64 (g*2^32)) (aligned : p.toNat%8=0) (room : p.toNat+24*g≤MEMORY_BYTES) :
    ∃ t,Steps keygenImage s (7+5*g) (10+5*g) t ∧ t.pc=0x1c84#64 ∧ t.getReg .x13=1 ∧ RegsPreserved regs s t ∧
          ∀ a,t.getMem a=(PacketZero.cleared s p g).getMem a :=by
  let a:=b1c50 s
  have nonzero : s.getReg .x11≠0#64:=by rw [count];intro eq;have f:=congrArg BitVec.toNat eq;change g%2^64=0 at f;omega
  have pos : a.pc=0x1c58#64 :=by change (if s.getReg .x11==0#64 then 0x1c84#64 else 0x1c58#64)=_;simp [nonzero]
  let b:=b1c58 a
  have edge : b.pc=0x1c68#64 :=rfl
  have endPtr : b.getReg .x10=PacketZero.offset p g :=by
    have rhs : a.getReg .x12+BinOp.eval .mulhu (a.getReg .x16) 0x1800000000#64=PacketZero.offset p g:=by
      rw [show a.getReg .x12=p from outReg,show a.getReg .x16=BitVec.ofNat 64 (g*2^32) from wide]
      exact congrArg (p+·) (PacketZero.span g limit)
    exact (stopAddress a).trans rhs
  obtain ⟨u,inner,last,frame,mem⟩:=PacketZero.run ShrincsGolfCandidate.Caps2833.PacketZeroKeygen.physical b p g (by rw [if_neg (by omega : g≠0)];exact edge)
    outReg endPtr aligned room
  let t:=b1c7c u
  have i0:=b1c50_steps s pc (by trivial)
  have i1:=b1c58_steps a pos (by trivial)
  have i2:=b1c7c_steps u last (by trivial)
  have rr0 : RegsPreserved regs s a:=SymState.regsPreserved (by decide) s _
  have rr1 : RegsPreserved regs a b:=SymState.regsPreserved (by decide) a _
  have rr2 : RegsPreserved regs u t:=SymState.regsPreserved (by decide) u _
  refine ⟨t,(((i0.trans i1).trans inner).trans i2).of_eq (by omega) (by omega),rfl,?_,?_,?_⟩
  · exact (frame .x13 (by decide)).trans rfl
  · intro j h
    have keep : j∉PacketZero.regs:=by cases j <;> first | exact False.elim (h (by decide)) | decide
    exact (rr2 j h).trans ((frame j keep).trans ((rr1 j h).trans (rr0 j h)))
  · intro x;exact (mem x).trans (PacketZero.congr_cleared s b p g (fun _=>rfl) x)
#print axioms length
#print axioms fallback
end ShrincsGolfCandidate.Caps2833.PacketVerdictKeygen
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketZero
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 260000

def field (p : Word) (i : Nat) (k : Fin 3) : Word := p+BitVec.ofNat 64 (24*i+8*k.val)

theorem shift (p : Word) (i : Nat) (k : Fin 3) : field (p+24#64) i k=field p (i+1) k :=by
  unfold field;rw [BitVec.add_assoc,show 24#64=BitVec.ofNat 64 24 from rfl,←BitVec.ofNat_add]
  exact congrArg (p+·) (congrArg (BitVec.ofNat 64) (by omega))

theorem free (s : MachineState) (p : Word) (n : Nat) (a : Word) (away : ∀ i<n,∀ k : Fin 3,a≠field p i k) :
    (cleared s p n).getMem a=s.getMem a :=by
  induction n generalizing p s with
  | zero=>rfl
  | succ n ih=>
    rw [cleared,ih (triple s p) (p+24#64) (fun i h k=>shift p i k ▸ away (i+1) (by omega) k)]
    have h0:=away 0 (Nat.zero_lt_succ _) 0
    have h1:=away 0 (Nat.zero_lt_succ _) 1
    have h2:=away 0 (Nat.zero_lt_succ _) 2
    have e0 : field p 0 0=p:=by simp [field]
    rw [e0] at h0
    change a≠p+8#64 at h1
    change a≠p+16#64 at h2
    simp only [triple,MachineState.getMem_setMem_ne h0,MachineState.getMem_setMem_ne h1,MachineState.getMem_setMem_ne h2]

theorem field_nat (p : Word) (n : Nat) (h : p.toNat+24*n≤MEMORY_BYTES) (i : Nat) (hi : i<n) (k : Fin 3) :
    (field p i k).toNat=p.toNat+24*i+8*k.val :=by
  change _≤16777216 at h;have hk:=k.isLt
  simp only [field,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem at_slot (s : MachineState) (p : Word) (n : Nat) (room : p.toNat+24*n≤MEMORY_BYTES)
    (i : Nat) (inside : i<n) (k : Fin 3) : (cleared s p n).getMem (field p i k)=0 :=by
  induction n generalizing s p i with
  | zero=>omega
  | succ n ih=>
    have rng : p.toNat+24*(n+1)≤16777216:=room
    rw [cleared]
    cases i with
    | zero=>
      rw [free]
      · fin_cases k <;> simp [triple,field]
      · intro j hj l eq;rw [shift] at eq
        have a:=congrArg BitVec.toNat eq
        rw [field_nat p (n+1) room _ (by omega) _,field_nat p (n+1) room _ (by omega) _] at a
        have:=l.isLt;have:=k.isLt;omega
    | succ i=>
      rw [←shift]
      apply ih _ _ _ i (by omega)
      change _≤16777216
      simp only [BitVec.toNat_add];change (p.toNat+24)%2^64+24*n≤16777216;omega

#print axioms free
#print axioms at_slot
end ShrincsGolfCandidate.Caps2833.PacketZero
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketZeroSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxHeartbeats 450000

def b1c68Words : List (BitVec 32) := [0x00063823#32,0x00063423#32,0x00063023#32,0x01860613#32,0xfea618e3#32]
theorem b1c68At : CodeAt signImage 0x4028#64 b1c68Words :=
  Signer.Code.codeAt 3082 b1c68Words (by decide) (by decide +kernel)
shrincs_block b1c68Sym := symRun {noAlias:=true} b1c68Words 0x4028#64 6
abbrev b1c68 (s : MachineState) := b1c68Sym.res.toState s
theorem b1c68_steps (s : MachineState) (p : s.pc=0x4028#64) (valid : b1c68Sym.res.obligs s) :
    Steps signImage s 5 5 (b1c68 s) :=
  symRun_sound b1c68Sym b1c68At s p valid


end ShrincsGolfCandidate.Caps2833.PacketZeroSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketZeroSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open PacketZero
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 8192

theorem physical : Site signImage 0x4028#64 where
  one s p ip out a0 a1 a2 :=by
    have ok : b1c68Sym.res.obligs s :=by
      simp [Result.obligs,b1c68Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,out,a0,a1,a2]
    let t:=b1c68 s
    have run:=b1c68_steps s ip ok
    have endPc : t.pc=(if p+24#64=s.getReg .x10 then 0x4028#64+20#64 else 0x4028#64) := by
      change (if s.getReg .x12+24#64 !=s.getReg .x10 then 0x4028#64 else 0x403c#64)=_
      rw [out];by_cases e : p+24#64=s.getReg .x10 <;> simp [e]
    have f : RegsPreserved regs s t:=SymState.regsPreserved (by decide) s _
    exact ⟨t,run,endPc,congrArg (·+24#64) out,f,fun x=>by
      change memEval s b1c68Sym.res.st.mem x=(triple s p).getMem x
      simp only [b1c68Sym.res,memEval,Addr.eval,E.eval,out,BitVec.add_zero]
      by_cases h0 : x=p <;> by_cases h1 : x=p+8#64 <;> by_cases h2 : x=p+16#64 <;>
        simp [triple,h0,h1,h2]⟩
#print axioms physical
end ShrincsGolfCandidate.Caps2833.PacketZeroSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketVerdictSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

abbrev regs : List Reg := [.x10,.x12,.x13]

theorem length (s : MachineState) (n b : Nat) (small : n≤256) (width : b≤256)
    (pc : s.pc=0x3fec#64) (active : s.getReg .x15=BitVec.ofNat 64 n) (target : s.getReg .x14=BitVec.ofNat 64 b) :
    ∃ k t,Steps signImage s k k t ∧ k≤2 ∧ t.pc=(if n=b then 0x3ff4#64 else 0x4040#64) ∧
        (n=b→t.getReg .x10=s.getReg .x2+16#64) ∧ RegsPreserved [.x10] s t ∧ ∀ x,t.getMem x=s.getMem x :=by
  let a:=b1c2c s
  have act:=b1c2c_steps s pc (by trivial)
  by_cases eq:n=b
  · have same : s.getReg .x15=s.getReg .x14:=by rw [active,target,eq]
    have pos : a.pc=0x3ff0#64 :=by change (if s.getReg .x15 != s.getReg .x14 then 0x4040#64 else 0x3ff0#64)=_;simp [same]
    let t:=b1c30 a
    have r0 : RegsPreserved [.x10] s a:=SymState.regsPreserved (by decide) s _
    have r1 : RegsPreserved [.x10] a t:=SymState.regsPreserved (by decide) a _
    exact ⟨2,t,act.trans (b1c30_steps a pos (by trivial)),by decide,by rw [if_pos eq];rfl,
      fun _=>rfl,fun x h=>(r1 x h).trans (r0 x h),fun _=>rfl⟩
  · have diff : s.getReg .x15≠s.getReg .x14:=by
      rw [active,target];intro e;have f:=congrArg BitVec.toNat e;change n%2^64=b%2^64 at f;omega
    have pos : a.pc=0x4040#64 :=by change (if s.getReg .x15 != s.getReg .x14 then 0x4040#64 else 0x3ff0#64)=_;simp [diff]
    exact ⟨1,a,act,by decide,by rwa [if_neg eq],fun h=>(eq h).elim,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

theorem success (s : MachineState) (pc : s.pc=0x4040#64) :
    ∃ t,Steps signImage s 1 1 t ∧ t.pc=0x4044#64 ∧ t.getReg .x13=0 ∧ RegsPreserved regs s t ∧ ∀ x,t.getMem x=s.getMem x :=
  ⟨_,b1c80_steps s pc (by trivial),rfl,rfl,SymState.regsPreserved (by decide) s _,fun _=>rfl⟩

private theorem stopAddress (a : MachineState) : (b1c58 a).getReg .x10 = a.getReg .x12+BinOp.eval .mulhu (a.getReg .x16) 0x1800000000#64:=rfl

theorem fallback (s : MachineState) (g : Nat) (p : Word) (positive : 0<g) (limit : g≤512)
    (pc : s.pc=0x4010#64) (count : s.getReg .x11=BitVec.ofNat 64 g) (outReg : s.getReg .x12=p)
    (wide : s.getReg .x16=BitVec.ofNat 64 (g*2^32)) (aligned : p.toNat%8=0) (room : p.toNat+24*g≤MEMORY_BYTES) :
    ∃ t,Steps signImage s (7+5*g) (10+5*g) t ∧ t.pc=0x4044#64 ∧ t.getReg .x13=1 ∧ RegsPreserved regs s t ∧
          ∀ a,t.getMem a=(PacketZero.cleared s p g).getMem a :=by
  let a:=b1c50 s
  have nonzero : s.getReg .x11≠0#64:=by rw [count];intro eq;have f:=congrArg BitVec.toNat eq;change g%2^64=0 at f;omega
  have pos : a.pc=0x4018#64 :=by change (if s.getReg .x11==0#64 then 0x4044#64 else 0x4018#64)=_;simp [nonzero]
  let b:=b1c58 a
  have edge : b.pc=0x4028#64 :=rfl
  have endPtr : b.getReg .x10=PacketZero.offset p g :=by
    have rhs : a.getReg .x12+BinOp.eval .mulhu (a.getReg .x16) 0x1800000000#64=PacketZero.offset p g:=by
      rw [show a.getReg .x12=p from outReg,show a.getReg .x16=BitVec.ofNat 64 (g*2^32) from wide]
      exact congrArg (p+·) (PacketZero.span g limit)
    exact (stopAddress a).trans rhs
  obtain ⟨u,inner,last,frame,mem⟩:=PacketZero.run ShrincsGolfCandidate.Caps2833.PacketZeroSign.physical b p g (by rw [if_neg (by omega : g≠0)];exact edge)
    outReg endPtr aligned room
  let t:=b1c7c u
  have i0:=b1c50_steps s pc (by trivial)
  have i1:=b1c58_steps a pos (by trivial)
  have i2:=b1c7c_steps u last (by trivial)
  have rr0 : RegsPreserved regs s a:=SymState.regsPreserved (by decide) s _
  have rr1 : RegsPreserved regs a b:=SymState.regsPreserved (by decide) a _
  have rr2 : RegsPreserved regs u t:=SymState.regsPreserved (by decide) u _
  refine ⟨t,(((i0.trans i1).trans inner).trans i2).of_eq (by omega) (by omega),rfl,?_,?_,?_⟩
  · exact (frame .x13 (by decide)).trans rfl
  · intro j h
    have keep : j∉PacketZero.regs:=by cases j <;> first | exact False.elim (h (by decide)) | decide
    exact (rr2 j h).trans ((frame j keep).trans ((rr1 j h).trans (rr0 j h)))
  · intro x;exact (mem x).trans (PacketZero.congr_cleared s b p g (fun _=>rfl) x)
#print axioms length
#print axioms fallback
end ShrincsGolfCandidate.Caps2833.PacketVerdictSign
end

section
namespace ShrincsGolfCandidate.Caps2833.PrivateQuery
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Requests ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option exponentiation.threshold 1024

/-- The private packet address contains the low 128 secret bits in words 2 and 3. -/
theorem words (sk : SecretKey) (tag l tree idx : Nat) :
  qBlock1 (.ofNat 64 (tag+256*l+4096*idx)) (.ofNat 64 tree)
    (sk.extractLsb' 0 64) (sk.extractLsb' 64 64) 0 0 0 0 = Logical.privateQuery sk tag l tree idx := by
  unfold qBlock1 Logical.privateQuery
  apply congrArg (fun x : BitVec 512 => (⟨0,x⟩ : Query))
  unfold packWords
  apply congrArg (BitVec.ofNat 512)
  simp [Fin.sum_univ_succ,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  omega

theorem physical (s : MachineState) (sk : SecretKey) (tag l tree idx : Nat) (src : Word)
    (h10 : s.getReg .x10=src) (h11 : s.getReg .x11=64#64) (aligned : src.toNat%8=0)
    (inside : src.toNat+64 < 2^64)
    (m0 : s.getMem src=.ofNat 64 (tag+256*l+4096*idx)) (m1 : s.getMem (src+8)=.ofNat 64 tree)
    (m2 : s.getMem (src+16)=sk.extractLsb' 0 64) (m3 : s.getMem (src+24)=sk.extractLsb' 64 64)
    (m4 : s.getMem (src+32)=0) (m5 : s.getMem (src+40)=0) (m6 : s.getMem (src+48)=0) (m7 : s.getMem (src+56)=0) :
    hashInput s=Logical.privateQuery sk tag l tree idx :=
  (hashInput_eq_qBlock1 s src h10 h11 aligned inside _ _ _ _ _ _ _ _ m0 m1 m2 m3 m4 m5 m6 m7).trans
    (words sk tag l tree idx)

#print axioms physical
end ShrincsGolfCandidate.Caps2833.PrivateQuery
end
