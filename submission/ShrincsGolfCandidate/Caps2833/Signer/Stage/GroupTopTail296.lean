import ShrincsGolfCandidate.Caps2833.Signer.Stage.LowBeginLength
import ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirstLoop
import ShrincsGolfCandidate.Caps2833.Signer.Stage.TapeArguments
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Signer.Stage.EntryState

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopTail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev W(n:Nat):Word:=.ofNat 64 n
private theorem fields:Groups.desc (3:Fin 4) (13)=⟨296,6188,3120⟩:=by decide +revert +kernel
theorem run(base s:MachineState)(sk:SecretKey)(p:Position)(prior:List Dig)
 (initial:Input base sk p (3:Fin 4))(st:Core base s p (3:Fin 4))(full:Groups.Full s (route p) (3:Fin 4) prior (13))
 (used:13<Groups.count (route p) (3:Fin 4))(len:prior.length=3120)(pc:s.pc=0x140c#64):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 3 (treeId p (3:Fin 4)) b)) 150 (3120)) 3505000
  (fun t ans fee=>GroupDone base s t p (3:Fin 4) (13) prior ans 0x14ac#64 false fee):=by
  let h:=b143c (b140c s)
  have desc:=fields 
  obtain ⟨sk0,sk1⟩:=keys initial st
  obtain ⟨headSteps,sitePC,siteInput,siteAddr,siteStop,siteInc,headReg,headMem⟩:=
    HeaderTopTail296.form s sk (treeId p (3:Fin 4)) pc st.registers.1 st.registers.2.2.1 sk0 sk1 
  have query:=TopTail296.hash_loop sk 3 (treeId p (3:Fin 4)) 150 (3120) 0 h (by decide) sitePC siteInput siteAddr siteStop siteInc
  let body:=SimRun.steps_then headSteps query
  have fullRun:=body.then_steps_var (M:=3500010) (Q:=fun t ans fee=>GroupDone base s t p (3:Fin 4) (13) prior ans 0x14ac#64 false fee)
  apply (fullRun ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t xs fee ⟨cost,done,_,rfl⟩ _
  let u:=b1494 t
  obtain ⟨go,pcU,rawU,gU,dU,raU,trReg,trMem⟩:=TransferTopTail296.run t done.pc 
  have F(x:Word)(hx:retained x):u.getMem x=s.getMem x:=
    (trMem _).trans ((hash_frame h t 150 (by decide) done.frame x hx).trans (from_header s h headMem x hx))
  have R:RegsPreserved (clobbers false) s u:=by
    have checked:∀q:Reg,q∉clobbers false→q∉[.x1,.x10,.x11,.x12] ∧ q∉TopTail296.temps ∧ q∉[.x10,.x13,.x14,.x15]:=by intro q;cases q <;>decide
    intro q hq;obtain ⟨a,b,c⟩:=checked q hq;exact (trReg q a).trans ((done.regs q b).trans (headReg q c))
  have csafe:∀q:Reg,q∈preserved→q∉clobbers false:=by intro q;cases q <;>decide
  have state:=st.move (fun q hq=>R q (csafe q hq)) (fun x hx=>F x (Or.inl hx))
  have pool:=Groups.keep (Nat.le_of_lt used) full (fun x lo hi=>F x (Or.inr ⟨lo,hi⟩))
  have word(j:Nat)(hj:j<xs.length)(b:Fin 4):u.getMem (tapeLoc j b)=(xs[j]?.getD 0).extractLsb' (64*b.val) 64:=
    (trMem _).trans (by simpa only [Nat.zero_add] using TopTail296.tape_words t xs 0 done.vals j hj b)
  obtain ⟨nn,cc,v,steps,ns,cs,ok⟩:=decoded (13) used prior xs initial state pool (by simpa only [desc] using len)
    (by rw [desc];exact done.length.trans (by decide : 150=physicalCount 296)) word pcU rawU (by simpa only [desc] using gU) (by simpa only [Groups.dest,desc] using dU) 0x14ac#64 raU (by decide)
  refine ⟨_+nn,_+cc,v,by omega,go.trans steps,ok.pc,ok.core,ok.full,?_,fun x hx=>(ok.mem x hx).trans (F x (Or.inl hx)),?_,by rw [desc];exact done.length.trans (by decide : 150=physicalCount 296),?_⟩
  · have sub:∀q:Reg,q∉clobbers false→q∉callerSaved:=by intro q;cases q <;>decide
    intro q hq;exact (ok.regs q (sub q hq)).trans (R q hq)
  · intro no;contradiction
  · rw [done.cost];simp only [ExecCost.add,ORACLE_QUERY_RISCV_CYCLES] <;>omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopTail296
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferTopTail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem run(s:MachineState)(pc:s.pc=0x132c#64):
    let t:=b132c s
    Steps signImage s 6 6 t ∧ t.pc=0x3d50#64 ∧ t.getReg .x10=0x160000#64 ∧ t.getReg .x11=44#64 ∧
    t.getReg .x12=BitVec.ofNat 64 (0x220000+24*(2560)) ∧ t.getReg .x1=0x1344#64 ∧
    t.getReg .x9=0x22f000#64 ∧ RegsPreserved [.x1,.x9,.x10,.x11,.x12] s t ∧ ∀x:Word,t.getMem x=s.getMem x:=by
  refine ⟨b132c_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,rfl,SymState.regsPreserved (st:=b132cSym.res.st) (by decide) s _,fun _=>rfl⟩
  rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferTopTail44
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopTail44
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev W(n:Nat):Word:=.ofNat 64 n
private theorem fields:Groups.desc (3:Fin 4) (5)=⟨44,2560,1290⟩:=by decide +revert +kernel
theorem run(base s:MachineState)(sk:SecretKey)(p:Position)(prior:List Dig)
 (initial:Input base sk p (3:Fin 4))(st:Core base s p (3:Fin 4))(full:Groups.Full s (route p) (3:Fin 4) prior (5))
 (used:5<Groups.count (route p) (3:Fin 4))(len:prior.length=1290)(pc:s.pc=0x12a8#64):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 3 (treeId p (3:Fin 4)) b)) 24 (1290)) 3505000
  (fun t ans fee=>GroupDone base s t p (3:Fin 4) (5) prior ans 0x1344#64 true fee):=by
  let h:=b12d8 (b12a8 s)
  have desc:=fields 
  obtain ⟨sk0,sk1⟩:=keys initial st
  obtain ⟨headSteps,sitePC,siteInput,siteAddr,siteStop,siteInc,headReg,headMem⟩:=
    HeaderTopTail44.form s sk (treeId p (3:Fin 4)) pc st.registers.1 st.registers.2.2.1 sk0 sk1 
  have query:=TopTail44.hash_loop sk 3 (treeId p (3:Fin 4)) 24 (1290) 0 h (by decide) sitePC siteInput siteAddr siteStop siteInc
  let body:=SimRun.steps_then headSteps query
  have fullRun:=body.then_steps_var (M:=3500010) (Q:=fun t ans fee=>GroupDone base s t p (3:Fin 4) (5) prior ans 0x1344#64 true fee)
  apply (fullRun ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t xs fee ⟨cost,done,_,rfl⟩ _
  let u:=b132c t
  obtain ⟨go,pcU,rawU,gU,dU,raU,set9,trReg,trMem⟩:=TransferTopTail44.run t done.pc 
  have F(x:Word)(hx:retained x):u.getMem x=s.getMem x:=
    (trMem _).trans ((hash_frame h t 24 (by decide) done.frame x hx).trans (from_header s h headMem x hx))
  have R:RegsPreserved (clobbers true) s u:=by
    have checked:∀q:Reg,q∉clobbers true→q∉[.x1,.x9,.x10,.x11,.x12] ∧ q∉TopTail44.temps ∧ q∉[.x10,.x13,.x14,.x15]:=by intro q;cases q <;>decide
    intro q hq;obtain ⟨a,b,c⟩:=checked q hq;exact (trReg q a).trans ((done.regs q b).trans (headReg q c))
  have csafe:∀q:Reg,q∈preserved→q∉clobbers true:=by intro q;cases q <;>decide
  have state:=st.move (fun q hq=>R q (csafe q hq)) (fun x hx=>F x (Or.inl hx))
  have pool:=Groups.keep (Nat.le_of_lt used) full (fun x lo hi=>F x (Or.inr ⟨lo,hi⟩))
  have word(j:Nat)(hj:j<xs.length)(b:Fin 4):u.getMem (tapeLoc j b)=(xs[j]?.getD 0).extractLsb' (64*b.val) 64:=
    (trMem _).trans (by simpa only [Nat.zero_add] using TopTail44.tape_words t xs 0 done.vals j hj b)
  obtain ⟨nn,cc,v,steps,ns,cs,ok⟩:=decoded (5) used prior xs initial state pool (by simpa only [desc] using len)
    (by rw [desc];exact done.length.trans (by decide : 24=physicalCount 44)) word pcU rawU (by simpa only [desc] using gU) (by simpa only [Groups.dest,desc] using dU) 0x1344#64 raU (by decide)
  refine ⟨_+nn,_+cc,v,by omega,go.trans steps,ok.pc,ok.core,ok.full,?_,fun x hx=>(ok.mem x hx).trans (F x (Or.inl hx)),?_,by rw [desc];exact done.length.trans (by decide : 24=physicalCount 44),?_⟩
  · have sub:∀q:Reg,q∉clobbers true→q∉callerSaved:=by intro q;cases q <;>decide
    intro q hq;exact (ok.regs q (sub q hq)).trans (R q hq)
  · intro _;exact (ok.regs .x9 (by decide)).trans set9
  · rw [done.cost];simp only [ExecCost.add,ORACLE_QUERY_RISCV_CYCLES] <;>omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopTail44
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Top
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec PacketContract Signer.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
def done(base t:MachineState)(p:Position)(xs:List Dig):Prop:=
 t.pc=0x14ac#64 ∧ Core base t p 3 ∧ Groups.Full t (route p) 3 xs 14
def req(sk:SecretKey)(p:Position)(b:Nat):=ask (privateQuery sk 45 3 (treeId p 3) b)

private theorem short_packet {base t:MachineState}{p:Position}{sk:SecretKey}{prior:List Dig}
 (initial:Input base sk p 3)(phase:First.phase base p t prior 5)(len:prior.length=1290):
 SimRun signImage t (batch (req sk p) 24 1290) 3505010 (rate (fun u xs=>Deep.phase base p u (prior++xs) 0) 24 5100010):=by
 obtain ⟨core,full,shape⟩:=phase
 have group:=GroupTopTail44.run base t sk p prior initial core full (by decide : 5<14) len (by simpa using shape.pc)
 apply group.then_steps_var (M:=10)
 rintro u xs fee a _
 obtain ⟨step,now,cs,mem⟩:=deep_begin a.core a.pc (a.fixed rfl)
 have full':=Groups.keep (show 5+1≤Groups.count (route p) 3 from by change 5+1≤14;decide) a.full (fun x _ _=>mem x)
 exact ⟨10,10,_,le_rfl,step,⟨cs,full',now⟩,a.len.trans (by decide),by change fee.cycles+10≤5100010;have:=a.cycles;omega⟩

private theorem last_packet {base t:MachineState}{p:Position}{sk:SecretKey}{prior:List Dig}
 (initial:Input base sk p 3)(phase:Deep.phase base p t prior 7)(len:prior.length=3120):
 SimRun signImage t (batch (req sk p) 150 3120) 3505000 (rate (fun u xs=>done base u p (prior++xs)) 150 5100000):=by
 obtain ⟨core,full,shape⟩:=phase
 have group:=GroupTopTail296.run base t sk p prior initial core full (by decide : 13<14) len (by simpa using shape.pc)
 apply group.conseq le_rfl
 rintro u xs fee a _
 exact ⟨⟨a.pc,a.core,a.full⟩,a.len.trans (by decide),a.cycles⟩

theorem all_groups (base s:MachineState)(sk:SecretKey)(p:Position)(initial:Input base sk p 3)(core:Core base s p 3)(pc:s.pc=0x11e8#64):
 SimRun signImage s (batch (req sk p) 3270 0) 50000000 (rate (fun t xs=>done base t p xs) 3270 72000000):=by
 obtain ⟨boot,st,cp,_⟩:=first_begin core pc
 let u:=b11e8 s
 have full:Groups.Full u (route p) 3 [] 0:=by intro i h;omega
 have pre:=First.all_groups base u sk p [] initial ⟨cp,full,st⟩ rfl
 have first:SimRun signImage s (batch (req sk p) 1290 0) (8+groupSteps*5) (rate (fun t xs=>First.phase base p t xs 5) 1290 (8+groupFee*5)):=by
   apply (SimRun.steps_then boot pre).conseq le_rfl
   rintro t xs fee ⟨b,⟨phase,len,cap⟩,_,rfl⟩ _
   exact ⟨by simpa only [List.nil_append] using phase,len,by change 8+b.cycles≤_;omega⟩
 have second:=join (req sk p) 1290 24 _ 3505010 _ 5100010
    (fun t xs=>First.phase base p t xs 5) (fun t xs=>Deep.phase base p t xs 0) first
    (fun t prior h len=>short_packet initial h len)
 have third:=join (req sk p) 1314 1806 _ (groupSteps*7) _ (groupFee*7)
    (fun t xs=>Deep.phase base p t xs 0) (fun t xs=>Deep.phase base p t xs 7) second
    (fun t prior h len=>Deep.all_groups base t sk p prior initial h len)
 have fourth:=join (req sk p) 3120 150 _ 3505000 _ 5100000
    (fun t xs=>Deep.phase base p t xs 7) (fun t xs=>done base t p xs) third (fun t prior h len=>last_packet initial h len)
 apply fourth.conseq (by decide)
 intro t xs fee out _;exact ⟨out.1,out.2.1,le_trans out.2.2 (by decide)⟩
#print axioms all_groups
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Top
end
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000

def TopExit := ∀ {base s:MachineState}{sk:SecretKey}{p:Position}{tape:List Dig},
  Input base sk p 3 → Core base s p 3 → Groups.Full s (route p) 3 tape (Groups.count (route p) 3) →
  s.pc=0x14ac#64 → ∃ t,Steps signImage s 11 11 t ∧
  ∀ c:ExecCost,c.cycles≤250000000→Output base t p 3 tape c

def LowerBegin := ∀ {base s:MachineState}{sk:SecretKey}{p:Position}{k:Fin 4},
  Input base sk p k → Core base s p k → k.val≠3 → s.pc=0x14c0#64 →
  s.getReg .x11=(if route p then 1#64 else 0#64) →
  ∃ t, Steps signImage s 24 24 t ∧ Low t (route p) k 0 ∧ Core base t p k ∧ ∀ x,t.getMem x=s.getMem x

def LowerExit := ∀ {base s:MachineState}{sk:SecretKey}{p:Position}{k:Fin 4}{tape:List Dig},
  Input base sk p k → Core base s p k → Groups.Full s (route p) k tape (Groups.count (route p) k) →
  k.val≠3 → Low s (route p) k (Groups.count (route p) k) → ∃ t,Steps signImage s 7 7 t ∧
  ∀ c:ExecCost,c.cycles≤250000000→Output base t p k tape c

private theorem top (finish:TopExit)(s:MachineState)(sk:SecretKey)(p:Position)(input:Input s sk p 3):
  SimRun signImage s (batch (Top.req sk p) 3270 0) 200000000 (Output s · p 3 · ·):=by
  obtain ⟨step,pc,core,_⟩:=enter s sk p 3 input
  have work:=Top.all_groups s (entry s) sk p input core (by simpa using pc)
  have posts:=(SimRun.steps_then step work).then_steps_var (M:=11) (Q:=fun t xs c=>Output s t p 3 xs c)
  apply (posts ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t xs fee ⟨c,⟨⟨pc',core',full⟩,_,lim⟩,_,rfl⟩ _
  obtain ⟨u,ep,done⟩:=finish input core' full pc'
  exact ⟨11,11,u,le_rfl,ep,done _ (by change 21+c.cycles+11≤250000000;omega)⟩

private theorem lower (beginLow:LowerBegin)(finish:LowerExit)(s:MachineState)(sk:SecretKey)(p:Position)(k:Fin 4)
    (non:k.val≠3)(input:Input s sk p k):
  SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 k.val (treeId p k) b)) (258*Groups.count (route p) k) 0)
     200000000 (Output s · p k · ·):=by
  obtain ⟨step,pc,core,flag⟩:=enter s sk p k input
  obtain ⟨a,step',ready,core',_⟩:=beginLow input core non (by simpa only [if_neg non] using pc) flag
  have full:Groups.Full a (route p) k [] 0:=by intro i h;omega
  have work:=Low.all_groups s a sk p k non [] input ⟨core',full,ready⟩ rfl
  have posts:=(SimRun.steps_then (step.trans step') work).then_steps_var (M:=7) (Q:=fun t xs c=>Output s t p k xs c)
  have max:Groups.count (route p) k≤46:=(Groups.size _ _).1
  apply (posts ?_).conseq (by unfold groupSteps;omega) (fun _ _ _ out _=>out)
  rintro t xs fee ⟨c,⟨⟨stable,filled,regs⟩,_,lim⟩,_,rfl⟩ _
  obtain ⟨u,ep,done⟩:=finish input stable (by simpa only [List.nil_append] using filled) non regs
  exact ⟨7,7,u,le_rfl,ep,done _ (by change 45+c.cycles+7≤250000000;unfold groupFee at lim;omega)⟩

theorem run_of (beginLow:LowerBegin)(finishTop:TopExit)(finishLow:LowerExit): Run:=by
  intro s sk p k input
  by_cases upper:k.val=3
  · have eq:k=(3:Fin 4):=Fin.ext upper
    subst k
    exact top finishTop s sk p input
  · simpa only [tapeLength,Groups.count,if_neg upper] using lower beginLow finishLow s sk p k upper input

#print axioms run_of
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end
end
