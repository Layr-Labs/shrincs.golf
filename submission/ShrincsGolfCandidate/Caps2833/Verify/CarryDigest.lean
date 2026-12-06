import ShrincsGolfCandidate.Caps2833.Verify.CarryTables
import ShrincsGolfCandidate.Caps2833.Verify.ChainLoop
import ShrincsGolfCandidate.Caps2833.Verify.LeafSlot
import ShrincsGolfCandidate.Caps2833.Verify.CarryMath
import ShrincsGolfCandidate.Caps2833.Verify.DigestGuardFrame
import ShrincsGolfCandidate.Caps2833.Verify.DigitStable
import ShrincsGolfCandidate.Caps2833.Verify.MergeResult
import ShrincsGolfCandidate.Caps2833.Verify.DigitStore
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterSlots
import ShrincsGolfCandidate.Caps2833.Verify.Geometry
import ShrincsGolfCandidate.Caps2833.Verify.BootStable
import ShrincsGolfCandidate.Caps2833.Verify.CarryControl
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigestGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Logical
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem digest_value (a : BitVec 256) : pairNat (Projection.wordAt a 0) (DigestCall.upper a)=project 112 a := by
  have upper:(DigestCall.upper a).toNat=(project 112 a)/2^64:=Terminal.upper_eq a
  have low:(Projection.wordAt a 0).toNat=(project 112 a)%2^64:=by
    simp only [Projection.wordAt,Logical.project,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow];norm_num;omega
  simp only [pairNat,upper,low];omega

theorem from_hash (s:MachineState) (p:s.pc=0x1684#64) (r:Bool) (l:Fin 4) (layout:Layout s r l)
    (a:BitVec 256) (val:(s.getReg .x11,s.getReg .x12)=(Projection.wordAt a 0,DigestCall.upper a)) :
  let out:=readRank (params r l.val) (project 112 a)
  ∃ (n:Nat) (t:MachineState), n≤13 ∧ Steps verifyImage s n n t ∧
    t.pc=(if out.isSome then 0x16c4#64 else 0x1a2c#64) ∧ (∀ addr,t.getMem addr=s.getMem addr) :=by
  have x:=congrArg Prod.fst val
  have y:=congrArg Prod.snd val
  change s.getReg .x11=Projection.wordAt a 0 at x
  change s.getReg .x12=DigestCall.upper a at y
  have v:pairNat (s.getReg .x11) (s.getReg .x12)=project 112 a:=by rw [x,y,digest_value]
  obtain ⟨step,branch⟩:=check0 s p
  rw [v] at branch
  by_cases zero:project 112 a=0
  · refine ⟨2,b1684 s,by decide,step,?_,fun _=>rfl⟩
    simpa [readRank,zero] using branch
  · let u:=b1684 s
    have reach:u.pc=0x168c#64:=by simpa only [zero,if_false] using branch
    have here:Layout u r l:=⟨layout.stack,layout.row,layout.route,layout.readonly⟩
    obtain ⟨n,t,c,part,whereAt,mem⟩:=compare u reach here
    have keep:pairNat (u.getReg .x11) (u.getReg .x12)=project 112 a:=v
    rw [keep] at whereAt
    refine ⟨2+n,t,by omega,step.trans part,?_,mem⟩
    by_cases valid:project 112 a≤(params r l.val).words*(params r l.val).divisor
    · simpa [readRank,zero,valid,Nat.not_lt.mpr valid] using whereAt
    · simpa [readRank,zero,valid,Nat.lt_of_not_ge valid] using whereAt

#print axioms from_hash
end ShrincsGolfCandidate.Caps2833.Verify.DigestGuard
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.DigestGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine Parameters
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Passed (s t:MachineState) (r:Bool) (l:Fin 4) (v:Nat):Prop where
 pc:t.pc=0x16c4#64
 positive:0<v
 upper:v≤(params r l.val).words*(params r l.val).divisor
 value:pairNat (t.getReg .x11) (t.getReg .x12)=v
 zero:t.getReg .x13=0#64
 layer:t.getReg .x10=.ofNat 64 (layer r l)
 index:t.getReg .x14=.ofNat 64 (16*Parameters.layer r l)

structure Rejected (t:MachineState) (r:Bool) (l:Fin 4) (v:Nat):Prop where
 pc:t.pc=0x1a2c#64
 none:readRank (params r l.val) v=none

theorem classify (s:MachineState) (pc:s.pc=0x1684#64) (r:Bool) (l:Fin 4) (v:Nat)
    (env:Layout s r l) (words:pairNat (s.getReg .x11) (s.getReg .x12)=v):
    ∃n t,n≤13 ∧ Steps verifyImage s n n t ∧ (∀q,t.getMem q=s.getMem q) ∧
       (∀k,untouched k→t.getReg k=s.getReg k) ∧ (Rejected t r l v ∨ Passed s t r l v):=by
  let u:=b1684 s
  obtain ⟨step,branch⟩:=check0 s pc
  rw [words] at branch
  have regs (k:Reg) (hk:untouched k):u.getReg k=s.getReg k:=by
    rcases hk with ⟨no,_,_,_⟩
    cases k <;>first|rfl|contradiction
  by_cases zero:v=0
  · rw [if_pos zero] at branch
    exact ⟨2,u,by decide,step,fun _=>rfl,regs,Or.inl ⟨branch,by simp [readRank,zero]⟩⟩
  · rw [if_neg zero] at branch
    have layout:Layout u r l:=⟨env.stack,env.row,env.route,env.readonly⟩
    obtain ⟨n,t,ns,part,whereAt,frame⟩:=compare_framed u branch layout
    have raw:pairNat (u.getReg .x11) (u.getReg .x12)=v:=words
    rw [raw] at whereAt
    refine ⟨2+n,t,by omega,step.trans part,frame.memory,fun k h=>(frame.registers _ h).trans (regs k h),?_⟩
    by_cases valid:v≤(params r l.val).words*(params r l.val).divisor
    · rw [if_pos valid] at whereAt
      apply Or.inr
      refine ⟨whereAt,by omega,valid,?_,frame.accumulator whereAt,frame.layerId,frame.layerOff⟩
      rw [frame.registers .x11 (by unfold untouched;decide),frame.registers .x12 (by unfold untouched;decide),raw]
    · rw [if_neg valid] at whereAt
      exact Or.inl ⟨whereAt,by simp [readRank,Nat.lt_of_not_ge valid]⟩
#print axioms classify
end ShrincsGolfCandidate.Caps2833.Verify.DigestGuard
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Inputs (s : MachineState) (raw : BitVec 256) (pk : PublicKey) : Prop where
  stack : s.getReg .x2=sp
  mask : s.getReg .x20=0xffffffffffff#64
  factor : s.getReg .x21=22193#64
  flag : s.getReg .x8=1#64
  link : s.getMem savedRA=0x1018#64
  pk0 : s.getMem 32#64=pk.extractLsb' 0 64
  pk1 : s.getMem 40#64=pk.extractLsb' 64 64
  w0 : s.getMem (sp+192#64)=Projection.wordAt raw 0
  w1 : s.getMem (sp+184#64)=Projection.wordAt raw 1
  w2 : s.getMem (sp+176#64)=Projection.wordAt raw 2
  w3 : s.getMem (sp+168#64)=Projection.wordAt raw 3

private theorem neqFlag (a b : Word) :
    (if BitVec.ult 0#64 (a ^^^ b) then (1#64 : Word) else 0#64) = (if a=b then 0#64 else 1#64) := by
  by_cases eq:a=b
  · subst b;simp
  · have nz:a^^^b≠0#64:=by
      intro e;apply eq
      have z:=congrArg (fun w : Word=>w^^^b) e
      simpa [BitVec.xor_assoc] using z
    have nonzero:0<(a^^^b).toNat:=by
      by_contra no;apply nz;apply BitVec.eq_of_toNat_eq;change (a^^^b).toNat=0;omega
    change (if decide (0<(a^^^b).toNat) then _ else _)=_
    rw [if_pos (by simpa only [decide_eq_true_eq] using nonzero),if_neg eq]

theorem compare (s : MachineState) (raw : BitVec 256) (pk : PublicKey) (i : Inputs s raw pk)
    (pc : s.pc=0x19e0#64) :
    ∃ (n c : Nat) (t : MachineState), n≤19 ∧ c≤31 ∧ Steps verifyImage s n c t ∧
      t.pc=0x1a2c#64 ∧ t.getReg .x2=sp ∧ t.getMem savedRA=0x1018#64 ∧
      (t.getReg .x8=0#64 ↔ BitVec.ofNat 128 (Logical.project 112 raw)=pk) := by
  let u:=b19e0 s
  have b:=b19e0_steps s pc (by simp [Result.obligs,b19e0Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,i.stack,sp] <;> decide)
  have cond:u.pc=(if !(s.getMem 32#64==s.getMem (s.getReg .x2+192#64)) then 0x1a2c#64 else 0x19f8#64):=rfl
  rw [i.stack,i.pk0,i.w0] at cond
  by_cases match0 : pk.extractLsb' 0 64=Projection.wordAt raw 0
  · have pass:u.pc=0x19f8#64:=by simpa [match0] using cond
    have tail:=b19f8_steps u pass (by simp [Result.obligs,b19f8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] <;> decide)
    have comparison (v : MachineState) :
      (b19f8 v).getReg .x8 =
        (if BitVec.ult 0#64 (v.getMem 40#64 ^^^
          (((rv64_remu (rv64_remu (v.getReg .x11) 36079#64 * v.getReg .x21+
            rv64_remu (v.getReg .x12) 36079#64) 36079#64) <<< 48) ||| (v.getReg .x10 &&& v.getReg .x20)))
          then 1#64 else 0#64) := rfl
    have v1:u.getReg .x10=Projection.wordAt raw 1:=by change s.getMem (s.getReg .x2+184#64)=_;rw [i.stack,i.w1]
    have v2:u.getReg .x12=Projection.wordAt raw 2:=by change s.getMem (s.getReg .x2+176#64)=_;rw [i.stack,i.w2]
    have v3:u.getReg .x11=Projection.wordAt raw 3:=by change s.getMem (s.getReg .x2+168#64)=_;rw [i.stack,i.w3]
    have mask:u.getReg .x20=0xffffffffffff#64:=i.mask
    have fac:u.getReg .x21=22193#64:=i.factor
    have pk1:u.getMem 40#64=pk.extractLsb' 64 64:=i.pk1
    have computed:=comparison u
    rw [v1,v2,v3,mask,fac,pk1,BitVec.add_comm,neqFlag] at computed
    change (b19f8 u).getReg .x8=(if pk.extractLsb' 64 64=upper raw then 0#64 else 1#64) at computed
    refine ⟨19,31,b19f8 u,by decide,by decide,b.trans tail,rfl,i.stack,i.link,?_⟩
    rw [computed,←equal_key]
    by_cases h:pk.extractLsb' 64 64=upper raw <;> simp [h,match0]
  · have reject:u.pc=0x1a2c#64:=by simpa [match0] using cond
    refine ⟨6,6,u,by decide,by decide,b,reject,i.stack,i.link,?_⟩
    change (s.getReg .x8=0#64 ↔ _)
    rw [i.flag,←equal_key];simp [match0]

theorem halt_compare (s : MachineState) (raw : BitVec 256) (pk : PublicKey) (i : Inputs s raw pk)
    (pc : s.pc=0x19e0#64) (fuel : Nat) :
    ∃ (result : Execution), Riscv.execute verifyImage (fuel+37) s=pure result ∧
      result.cycles≤49 ∧ result.compressions=0 ∧
      (result.exit=.success ↔ BitVec.ofNat 128 (Logical.project 112 raw)=pk) := by
  obtain ⟨n,c,t,hn,hc,steps,whereAt,stack,ra,passed⟩:=compare s raw pk i pc
  obtain ⟨r,finish,flag,_⟩:=ret_spec t whereAt stack ra
  have both:=steps.trans r
  have enough:fuel+37=(fuel+19-n+2)+(n+16):=by omega
  rw [enough,both.execute,Entry.from_halt _ finish,flag]
  refine ⟨_,rfl,?_,rfl,?_⟩
  · simp only [Execution.charge];omega
  · change ((if t.getReg .x8=0 then Exit.success else .failure)=.success ↔ _)
    by_cases zero:t.getReg .x8=0
    · rw [if_pos zero];simp [passed.mp zero]
    · have h:¬BitVec.ofNat 128 (Logical.project 112 raw)=pk:=fun e=>zero (passed.mpr e)
      rw [if_neg zero];simp [h]

#print axioms halt_compare
end ShrincsGolfCandidate.Caps2833.Verify.Terminal
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtReturn
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
structure Fail (s:MachineState) : Prop where
  pc:s.pc=0x1a2c#64
  stack:s.getReg .x2=Terminal.sp
  returnAddress:s.getMem Terminal.savedRA=0x1018#64
  flag:s.getReg .x8≠0#64

def Result (pk:PublicKey) (s:MachineState) : Option Dig→Prop
  | none=>Fail s
  | some d=>s.pc=0x19e0#64 ∧ Terminal.Inputs s d pk

def toBool (pk:PublicKey) : Option Dig→Bool
  | none=>false
  | some d=>BitVec.ofNat 128 (project 112 d)==pk

theorem done (s:MachineState) (pk:PublicKey) (v:Option Dig) (ok:Result pk s v) :
    SimRun verifyImage s (pure (toBool pk v)) 35 (Caller.ExitAt 47) :=by
  cases v with
  | none=>
    obtain ⟨step,pc,flag,_⟩:=Terminal.ret_spec s ok.pc ok.stack ok.returnAddress
    apply (SimRun.of_steps_val false step).conseq (by decide)
    rintro u b c ⟨rfl,rfl,rfl⟩ _
    refine ⟨pc,?_,by decide⟩
    rw [flag];exact ⟨fun h=>False.elim (ok.flag h),fun h=>Bool.noConfusion h⟩
  | some d=>
    obtain ⟨n,c,u,n_le,c_le,steps,atRet,ss,ra,passed⟩:=Terminal.compare s d pk ok.2 ok.1
    obtain ⟨final,pc,flag,_⟩:=Terminal.ret_spec u atRet ss ra
    apply (SimRun.of_steps_val (toBool pk (some d)) (steps.trans final)).conseq (by omega)
    rintro t b fee ⟨rfl,rfl,rfl⟩ _
    refine ⟨pc,?_,?_⟩
    · rw [flag]
      change u.getReg .x8=0#64 ↔ (BitVec.ofNat 128 (project 112 d)==pk)=true
      rw [beq_iff_eq]
      exact passed
    · change c+16≤47;omega

theorem after_ht (s:MachineState) (pk:PublicKey) (v:Forest.Verified) (n c:Nat)
    (ht:SimRun verifyImage s (HtOracle.verify v.decoded.position v.claim (htNodes v.decoded.route v.material)) n
       (fun t o cost=>Result pk t o ∧ cost.cycles≤c)) :
    SimRun verifyImage s (Caller.finish pk (some v)) (n+35) (Caller.ExitAt (c+47)) :=by
  have act:=ht.bind (m₂:=35) (ideal₂:=fun x=>pure (toBool pk x))
    (P₂:=fun _ _ _=>Caller.ExitAt 47) (fun t o _ p _=>done t pk o p.1)
  have shape:Caller.finish pk (some v)=
     (HtOracle.verify v.decoded.position v.claim (htNodes v.decoded.route v.material) >>= fun x=>pure (toBool pk x)):=by
    unfold Caller.finish
    apply congrArg (fun k=>HtOracle.verify v.decoded.position v.claim (htNodes v.decoded.route v.material) >>= k)
    funext x;cases x <;>rfl
  rw [shape]
  apply act.conseq le_rfl
  rintro t b price ⟨u,o,first,last,⟨_,cycles1⟩,_,⟨pc,result,cycles2⟩,_,rfl⟩ _
  exact ⟨pc,result,Nat.add_le_add cycles1 cycles2⟩

#check done
#check after_ht
end ShrincsGolfCandidate.Caps2833.Verify.HtReturn
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 600000
def Post (live : MachineState→Dig→Prop) (bound:Nat) (s:MachineState) (x:Option Dig) (c:ExecCost) :=
  (match x with | none=>HtReturn.Fail s | some d=>live s d) ∧ c.cycles≤bound

theorem compose (s:MachineState) (a:OracleComp HashSpec (Option Dig))
    (b:Dig→OracleComp HashSpec (Option Dig)) (m n c d:Nat)
    (mid out:MachineState→Dig→Prop) (first:SimRun verifyImage s a m (Post mid c))
    (second:∀ t x,mid t x → SimRun verifyImage t (b x) n (Post out d)) :
    SimRun verifyImage s (HtOracle.bindSome a b) (m+n) (Post out (c+d)) :=by
  unfold HtOracle.bindSome
  have full:=first.bind (m₂:=n) (ideal₂:=fun o=>match o with | none=>pure none | some x=>b x)
    (P₂:=fun _ _ _=>Post out d) (fun t o _ earlier _=>by
      cases o with
      | none=>
        apply (SimRun.of_steps_val (none:Option Dig) (Steps.refl (image:=verifyImage) t)).conseq (Nat.zero_le _)
        rintro z v fee ⟨rfl,rfl,rfl⟩ _
        exact ⟨earlier.1,Nat.zero_le d⟩
      | some x=>exact second t x earlier.1)
  have form : HtOracle.bindSome a b=(a >>= fun o=>match o with | none=>pure none | some x=>b x) :=by
    unfold HtOracle.bindSome
    apply congrArg (fun k=>a >>= k)
    funext x;cases x <;>rfl
  change SimRun verifyImage s (HtOracle.bindSome a b) _ _
  rw [form]
  apply full.conseq le_rfl
  rintro t o fee ⟨u,v,c1,c2,h1,_,h2,_,rfl⟩ _
  exact ⟨h2.1,Nat.add_le_add h1.2 h2.2⟩

theorem four (p:Position) (child:Dig) (ht:HT) (s:MachineState)
    (live1 live2 live3 final:MachineState→Dig→Prop)
    (n0 c0 n1 c1 n2 c2 n3 c3:Nat)
    (first:SimRun verifyImage s (HtOracle.opening p 0 child ht.o0) n0 (Post live1 c0))
    (second:∀t x,live1 t x → SimRun verifyImage t (HtOracle.opening p 1 x ht.o1) n1 (Post live2 c1))
    (third:∀t x,live2 t x → SimRun verifyImage t (HtOracle.opening p 2 x ht.o2) n2 (Post live3 c2))
    (last:∀t x,live3 t x → SimRun verifyImage t (HtOracle.opening p 3 x ht.o3) n3 (Post final c3)) :
    SimRun verifyImage s (HtOracle.verify p child ht) (n0+(n1+(n2+n3))) (Post final (c0+(c1+(c2+c3)))) :=by
  unfold HtOracle.verify
  apply compose _ _ _ _ _ _ _ _ _ first
  intro t x h1
  apply compose _ _ _ _ _ _ _ _ _ (second t x h1)
  intro u y h2
  exact compose _ _ _ _ _ _ _ _ _ (third u y h2) last

#check four
end ShrincsGolfCandidate.Caps2833.Verify.HtFold
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
abbrev sp:Word:=MergeCall.sp

def off (i:Fin 9):Nat:=match i.val with
 | 0 => 8 | 1 => 16 | 2 => 24 | 3 => 32 | 4 => 40 | 5 => 48 | 6 => 104 | 7 => 112 | _ => 392
def val (r:Bool) (i:Fin 9):Word:=match i.val with
 | 0 => if r then 1#64 else 0#64
 | 1 => SiblingGuard.limit
 | 2 => 0xffc578#64
 | 3 => if r then 4#64 else 0#64
 | 4 => HeightLoad.base r
 | 5 => if r then 0xffffffffffffffff#64 else 0xfffffffffffffffe#64
 | 6 => if r then 16#64 else 0#64
 | 7 => 0x1800000000#64
 | _ => 0x1018#64

def addr (i:Fin 9):Word:=sp+.ofNat 64 (off i)
def retained (q:Word):Prop:=q.toNat<2^21 ∨ 16337216≤q.toNat ∨ ∃ i:Fin 9,q=addr i
def Ram (s t:MachineState):=∀q,retained q→t.getMem q=s.getMem q
def Regs (s t:MachineState):=∀k,k∈[Reg.x2,.x8,.x20,.x21,.x26]→t.getReg k=s.getReg k

structure Static (s:MachineState) (p:Position) (pk:PublicKey) (m:Wire.Material):Prop where
 stack:s.getReg .x2=sp
 one:s.getReg .x8=1#64
 mask:s.getReg .x20=0xffffffffffff#64
 factor:s.getReg .x21=22193#64
 divisor:s.getReg .x26=36079#64
 slot:∀i,s.getMem (addr i)=val (route p) i
 ro:Initial.ReadOnly s
 material:Wire.RV.outputAt s (route p) m
 pk0:s.getMem 32#64=pk.extractLsb' 0 64
 pk1:s.getMem 40#64=pk.extractLsb' 64 64

theorem Static.keep {s t:MachineState} {p:Position} {pk:PublicKey} {m:Wire.Material}
    (env:Static s p pk m) (registers:Regs s t) (ram:Ram s t):Static t p pk m:=by
  refine ⟨(registers _ (by decide)).trans env.stack,(registers _ (by decide)).trans env.one,
    (registers _ (by decide)).trans env.mask,(registers _ (by decide)).trans env.factor,
    (registers _ (by decide)).trans env.divisor,fun i=>(ram _ (.inr (.inr ⟨i,rfl⟩))).trans (env.slot i),
    env.ro.preserve (fun q hi=>ram q (.inr (.inl hi))),MaterialFrame.material (fun a h=>ram a (.inl h)) _ _ env.material,
    (ram _ (.inl (by decide))).trans env.pk0,(ram _ (.inl (by decide))).trans env.pk1⟩

theorem Static.abort {s:MachineState} {p:Position} {pk:PublicKey} {m:Wire.Material} (env:Static s p pk m)
    (pc:s.pc=0x1a2c#64):HtReturn.Fail s:=
  ⟨pc,env.stack,env.slot 8,fun z=>by have h:=env.one;rw [z] at h;contradiction⟩
theorem Static.last {s:MachineState} {p:Position} {pk:PublicKey} {m:Wire.Material} (env:Static s p pk m)
    (raw:Dig) (pc:s.pc=0x19e0#64) (node:MergeCall.rawAt s raw):HtReturn.Result pk s (some raw):=
  ⟨pc,env.stack,env.mask,env.factor,env.one,env.slot 8,env.pk0,env.pk1,node.1,node.2.1,node.2.2.1,node.2.2.2⟩

structure At (s:MachineState) (p:Position) (l:Fin 4) (pk:PublicKey) (m:Wire.Material) (child:Dig):Prop extends Static s p pk m where
 pc:s.pc=0x158c#64
 index:s.getReg .x30=.ofNat 64 l.val
 table:s.getReg .x31=0x12000#64
 loc:s.getReg .x23=.ofNat 64 (Geometry.word p l)
 left:s.getReg .x1=.ofNat 64 (Geometry.rest p l)
 minusOne:s.getReg .x22=0xffffffffffffffff#64
 bias:s.getReg .x27=PathLoad.counterBias l
 childAt:MergeCall.rawAt s child
#print axioms Static.keep
#print axioms Static.last
end ShrincsGolfCandidate.Caps2833.Verify.LayerState
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192


theorem ram_obs8 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+8#64)=(routed s).getReg .x14:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_8 g gs).trans ((cell1524_8 e es).trans ((cell14f4_8 d ds)))
theorem ram_obs16 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+16#64)=(table s).getReg .x10:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_16 g gs)
theorem ram_obs24 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+24#64)=0xffc578#64:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_24 g gs).trans ((cell1524_24 e es))
theorem ram_obs32 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+32#64)=(routed s).getReg .x14<<<2:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_32 g gs).trans ((cell1524_32 e es).trans ((cell14f4_32 d ds)))
theorem ram_obs40 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+40#64)=(pointers s).getReg .x10+(pointers s).getReg .x14:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_40 g gs).trans ((cell1524_40 e es))
theorem ram_obs48 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+48#64)=(routed s).getReg .x11 ^^^ 0xffffffffffffffff#64:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_48 g gs).trans ((cell1524_48 e es).trans ((cell14f4_48 d ds)))
theorem ram_obs104 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+104#64)=(routed s).getReg .x14<<<4:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_104 g gs).trans ((cell1524_104 e es).trans ((cell14f4_104 d ds)))
theorem ram_obs112 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+112#64)=0x1800000000#64:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_112 g gs)
theorem ram_obs392 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+392#64)=s.getReg .x1:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_392 g gs).trans ((cell1524_392 e es).trans ((cell14f4_392 d ds).trans ((cell14c4_392 c cs).trans ((cell1494_392 f fs).trans ((cell1464_392 s ss))))))
theorem ram_obs192 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+192#64)=(frame s).getMem 0x1080#64:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_192 g gs).trans ((cell1524_192 e es).trans ((cell14f4_192 d ds).trans ((cell14c4_192 c cs).trans ((cell1494_192 f fs)))))
theorem ram_obs184 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+184#64)=(frame s).getMem 0x1088#64:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_184 g gs).trans ((cell1524_184 e es).trans ((cell14f4_184 d ds).trans ((cell14c4_184 c cs).trans ((cell1494_184 f fs)))))
theorem ram_obs176 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+176#64)=(frame s).getMem 0x1090#64:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_176 g gs).trans ((cell1524_176 e es).trans ((cell14f4_176 d ds).trans ((cell14c4_176 c cs).trans ((cell1494_176 f fs)))))
theorem ram_obs168 (s:MachineState) (ss:s.getReg .x2=caller):(start s).getMem (sp+168#64)=(copied s).getReg .x11:=by
  let f:=frame s;let c:=copied s;let d:=routed s;let e:=pointers s;let g:=table s;let u:=start s
  have fs:f.getReg .x2=sp:=frame_stack s ss
  have cs:c.getReg .x2=sp:=fs
  have ds:d.getReg .x2=sp:=fs
  have es:e.getReg .x2=sp:=fs
  have gs:g.getReg .x2=sp:=fs
  exact (cell1554_168 g gs).trans ((cell1524_168 e es).trans ((cell14f4_168 d ds).trans ((cell14c4_168 c cs))))
#print axioms ram_obs392
end ShrincsGolfCandidate.Caps2833.Verify.HtStart
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

private theorem realcopy (s:MachineState) (ss:s.getReg .x2=caller) (child:Dig)
    (base:∀ i:Fin 4,s.getMem (.ofNat 64 (0x1080+8*i.val))=Projection.wordAt child i.val):
    MergeCall.rawAt (start s) child:=by
  let f:=frame s
  have readF (i:Fin 4):f.getMem (.ofNat 64 (0x1080+8*i.val))=Projection.wordAt child i.val:=by
    apply Eq.trans _ (base i);rw [memory1464 s ss];fin_cases i <;>rfl
  have fourth: (copied s).getReg .x11=Projection.wordAt child 3:=(copy_regs f).2.trans (readF 3)
  exact ⟨(ram_obs192 s ss).trans (readF 0),(ram_obs184 s ss).trans (readF 1),(ram_obs176 s ss).trans (readF 2),(ram_obs168 s ss).trans fourth⟩

private theorem slot_values (u:MachineState) (p:Position)
    (s8:u.getMem (sp+8#64)=flagWord p) (s16:u.getMem (sp+16#64)=SiblingGuard.limit)
    (s24:u.getMem (sp+24#64)=0xffc578#64) (s32:u.getMem (sp+32#64)=flagWord p<<<2)
    (s40:u.getMem (sp+40#64)=0xffc534#64+(flagWord p<<<4))
    (s48:u.getMem (sp+48#64)=deepWord p ^^^ 0xffffffffffffffff#64)
    (s104:u.getMem (sp+104#64)=flagWord p<<<4) (s112:u.getMem (sp+112#64)=0x1800000000#64)
    (s392:u.getMem (sp+392#64)=0x1018#64):
    ∀i,u.getMem (LayerState.addr i)=LayerState.val (route p) i:=by
  intro i
  fin_cases i
  · exact s8
  · exact s16
  · exact s24
  · apply s32.trans;cases h:route p <;>simp [flagWord,h,LayerState.val]
  · apply s40.trans;cases h:route p <;>simp [flagWord,h,LayerState.val,HeightLoad.base] <;>rfl
  · apply s48.trans;cases h:route p <;>simp [deepWord,h,LayerState.val]
  · apply s104.trans;cases h:route p <;>simp [flagWord,h,LayerState.val]
  · exact s112
  · exact s392

private theorem late_regs (z:MachineState) (k:Reg) (good:k∈[Reg.x23,.x1,.x20,.x21]):
    (b1554 (b1524 z)).getReg k=z.getReg k:=by cases k <;>simp at good <;>rfl

theorem observe (s:MachineState) (p:Position) (ss:s.getReg .x2=caller) (link:s.getReg .x1=0x1018#64)
    (position:s.getMem 0x1100#64=nword (Address.flat p)) (child:Dig)
    (base:∀ i:Fin 4,s.getMem (.ofNat 64 (0x1080+8*i.val))=Projection.wordAt child i.val):
    let u:=start s
    (∀ i,u.getMem (LayerState.addr i)=LayerState.val (route p) i) ∧ MergeCall.rawAt u child ∧
    u.getReg .x23=nword (Geometry.word p 0) ∧ u.getReg .x1=nword (Geometry.rest p 0) ∧
    u.getReg .x20=0xffffffffffff#64 ∧ u.getReg .x21=22193#64:=by
  let c:=copied s
  let d:=routed s
  let e:=pointers s
  have pos:c.getMem 0x1100#64=nword (Address.flat p):=((stable s ss _ (.inl (by decide))).1).trans position
  obtain ⟨_,deep,flag,loc,left,mask,factor⟩:=registers c p (copy_regs (frame s)).1 pos
  have bias:e.getReg .x14=flagWord p <<< 4:=by change d.getReg .x14<<<4=_;rw [flag]
  have sum:e.getReg .x10+e.getReg .x14=0xffc534#64+(flagWord p<<<4):=congrArg (0xffc534#64+·) bias
  have fld:=slot_values (start s) p ((ram_obs8 s ss).trans flag) (ram_obs16 s ss) (ram_obs24 s ss)
    ((ram_obs32 s ss).trans (congrArg (fun x:Word=> x<<<(2:Nat)) flag)) ((ram_obs40 s ss).trans sum)
    ((ram_obs48 s ss).trans (congrArg (· ^^^ 0xffffffffffffffff#64) deep)) ((ram_obs104 s ss).trans bias)
    (ram_obs112 s ss) ((ram_obs392 s ss).trans link)
  exact ⟨fld,realcopy s ss child base,(late_regs e _ (by decide)).trans loc,(late_regs e _ (by decide)).trans left,
    (late_regs e _ (by decide)).trans mask,(late_regs e _ (by decide)).trans factor⟩
#print axioms observe
end ShrincsGolfCandidate.Caps2833.Verify.HtStart
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem physical_rom (s:MachineState) (data:Wire.RV.constantsAt verifyImage s):Initial.ReadOnly s:=by
 intro i hi
 have h:=data i (by change i<verifyData.length;rw [verifyData_length];exact hi)
 change s.getByte (.ofNat 64 (dataBase verifyImage)+BitVec.ofNat 64 i)=verifyData.getD i 0 at h
 rwa [verify_dataBase] at h

theorem entrance (s:MachineState) (pk:PublicKey) (v:Forest.Verified) (raw:Wire.Raw) (env:Caller.LayerArgs s pk v raw):
    Steps verifyImage s 66 66 (start s) ∧ LayerState.At (start s) v.decoded.position 0 pk v.material v.claim:=by
  obtain ⟨step,pc,stack⟩:=steps s env.entry env.stack
  obtain ⟨fields,node,loc,left,mask,factor⟩:=observe s _ env.stack env.ra env.position v.claim env.root
  have high (q:Word) (h:16337216≤q.toNat):(start s).getMem q=s.getMem q:=
    (stable s env.stack q (.inr (by change 14680064≤q.toNat;omega))).2
  have low (q:Word) (h:q.toNat<2^21):(start s).getMem q=s.getMem q:=
    (stable s env.stack q (.inl (by change q.toNat<14679664;omega))).2
  have ram:Wire.RV.outputAt s (route v.decoded.position) v.material:=by
    rw [←show v.decoded.route=route v.decoded.position from env.valid.1];exact env.material
  have fixed:LayerState.Static (start s) v.decoded.position pk v.material:=
    ⟨stack,rfl,mask,factor,rfl,fields,(physical_rom s env.rom).preserve high,MaterialFrame.material low _ _ ram,
      (low _ (by decide)).trans env.pk0,(low _ (by decide)).trans env.pk1⟩
  exact ⟨step,⟨fixed,pc,rfl,rfl,loc,left,rfl,rfl,node⟩⟩
#print axioms entrance
end ShrincsGolfCandidate.Caps2833.Verify.HtStart
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.PathMath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem srlw (i d : Nat) (ih:i<2^31) (dh:d<32) :
    BinOp.eval (.w .srl) (.ofNat 64 i) (.ofNat 64 d)=.ofNat 64 (i/2^d) := by
  let a:=BitVec.ofNat 64 i
  let b:=BitVec.ofNat 64 d
  change (((a.truncate 32) >>> ((b.truncate 32).toNat%32)).signExtend 64)=_
  have q: (a.truncate 32 >>> ((b.truncate 32).toNat%32))=BitVec.ofNat 32 (i/2^d) := by
    apply BitVec.eq_of_toNat_eq
    have si:i<2^32:=by omega
    have id:i<2^64:=by omega
    have sd:d<2^32:=by omega
    have dd:d<2^64:=by omega
    have sz:i/2^d<2^32:=lt_of_le_of_lt (Nat.div_le_self _ _) si
    simp only [a,b,BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt si,Nat.mod_eq_of_lt id,Nat.mod_eq_of_lt sd,
      Nat.mod_eq_of_lt dd,Nat.mod_eq_of_lt dh,Nat.mod_eq_of_lt sz]
  rw [q]
  apply BitVec.eq_of_toNat_eq
  have sm:i/2^d<2^31:=lt_of_le_of_lt (Nat.div_le_self _ _) ih
  have sm32 : i/2^d<2^32:=lt_trans sm (by decide)
  have sm64 : i/2^d<2^64:=lt_trans sm (by decide)
  have ms : (BitVec.ofNat 32 (i/2^d)).msb=false := by
    simp only [BitVec.msb_eq_decide,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm32]
    exact decide_eq_false (Nat.not_le.mpr sm)
  simp only [BitVec.toNat_signExtend,ms,Bool.false_eq_true,if_false,BitVec.toNat_setWidth,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt sm32,Nat.mod_eq_of_lt sm64,Nat.add_zero]

theorem parity (i : Nat) : ((BitVec.ofNat 64 i &&& 1#64)==0#64)=decide (i%2=0) := by
  have val : (BitVec.ofNat 64 i &&& 1#64).toNat=i%2:=by
    rw [show (1#64)=BitVec.ofNat 64 (2^1-1) from rfl,bv_and_mask_toNat _ _ (by decide),BitVec.toNat_ofNat];omega
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun h=>by rw [←val,h];rfl,fun h=>BitVec.eq_of_toNat_eq (val.trans h)⟩

theorem header (l offset d i : Nat) (small:offset+d<2^32) :
    ((BitVec.ofNat 64 (32+256*l)+(((BitVec.ofNat 64 offset+.ofNat 64 d) <<< 32) >>> 20))+
        (BitVec.ofNat 64 i <<< 16))=.ofNat 64 (32+256*l+4096*(offset+d)+65536*i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  norm_num;omega

def splitNode (v : Nat) : Word × Word × Word :=
  (.ofNat 64 v,.ofNat 64 (v/2^64%2^48),.ofNat 64 (v/2^112))
theorem pack (v : Nat) (small:v<2^128) :
    (((splitNode v).2.2 <<< 48) ||| (splitNode v).2.1)=BitVec.ofNat 64 (v/2^64) := by
  rw [BitVec.or_comm]
  unfold splitNode
  rw [bv_or_shift_eq_add (Nat.mod_lt _ (by decide):v/2^64%2^48<2^48) (by decide)
    (by omega:v/2^112*2^48<2^64)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat];omega

theorem project (a : BitVec 256) :
    (Projection.wordAt a 0, Projection.wordAt a 1 &&& 0xffffffffffff#64,
       Projection.residue (Projection.wordAt a 2) (Projection.wordAt a 3))=splitNode (Logical.project 112 a) := by
  have upper: (Projection.wordAt a 1 &&& 0xffffffffffff#64).toNat=(Projection.wordAt a 1).toNat%2^48 :=
    bv_and_mask_toNat _ 48 (by decide)
  have tail : (Projection.residue (Projection.wordAt a 2) (Projection.wordAt a 3)).toNat=(a.toNat/2^128)%36079:=
    (Projection.residue_value _ _).trans (by rw [Projection.high_halves])
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    simp only [splitNode,Logical.project,Projection.wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
    norm_num;omega
  · apply Prod.ext <;>apply BitVec.eq_of_toNat_eq
    · rw [upper]
      simp only [splitNode,Logical.project,Projection.wordAt,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat]
      norm_num;omega
    · rw [tail];simp only [splitNode,Logical.project,BitVec.toNat_ofNat];omega

#print axioms srlw
#print axioms project
end ShrincsGolfCandidate.Caps2833.Verify.PathMath
end
