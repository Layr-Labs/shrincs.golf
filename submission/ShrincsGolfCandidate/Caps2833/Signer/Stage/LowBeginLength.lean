import ShrincsGolfCandidate.Caps2833.Signer.Stage.TapeArguments
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Signer.Stage.EntryState
import ShrincsGolfCandidate.Caps2833.Signer.Stage.LowerQuery

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block Parameters
open F5_2871.Machine.Rv F5_2871.Machine.Base
open Forest.Physical.SignerTop (Facts evaluate Holds holds_cons holds_nil regval pcval)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace LowStart
theorem fetchLength (s:MachineState)(r:Bool)(k:Fin 4)(nk:k.val≠3)(pc:s.pc=0x14dc#64)
 (ar:s.getReg .x10=roff r)(ak:s.getReg .x12=koff k)(ro:rodata s):
 ∃t,Steps signImage s 5 5 t ∧ t.pc=0x14f0#64 ∧ t.getReg .x10=W (params r k.val).len ∧
 t.getReg .x22=s.getReg .x22 ∧ RegsPreserved changed s t ∧ ∀q,t.getMem q=s.getMem q := by
 let a:=b14dc s
 have fa:Holds s (secondFacts r k):=holds_cons ar (holds_cons ak (holds_nil _))
 have am:a.getReg .x10=lslot r k:=regval _ _ fa _ _ _ (fact₁ r k).2.2.2.2.2
 have ls₁:=b14dc_steps s pc (by trivial)
 have aro:rodata a:=fun x lo hi=>(show a.getMem x=s.getMem x from rfl).trans (ro x lo hi)
 obtain ⟨t,load,pct,ll,keep,mem⟩:=lRead a r k nk (by rfl) am aro
 have ar0:RegsPreserved changed s a:=SymState.regsPreserved (st:=b14dcSym.res.st) (by decide) s _
 exact ⟨t,ls₁.trans load,pct,ll,(keep _ (by decide)).trans (show a.getReg .x22=s.getReg .x22 from rfl),
   ar0.trans keep (fun _ h=>h) (by intro q mem;simp only [List.mem_singleton] at mem;subst q;decide),
   fun q=>(mem q).trans (show a.getMem q=s.getMem q from rfl)⟩
#print axioms fetchLength
end LowStart
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block Parameters
open F5_2871.Machine.Rv F5_2871.Machine.Base
open Forest.Physical.SignerTop (Facts evaluate Holds holds_cons holds_nil regval pcval)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace LowStart
theorem sized(s:MachineState)(r:Bool)(k:Fin 4)(nk:k.val≠3)(pc:s.pc=0x14f0#64)
 (ll:s.getReg .x10=W (params r k.val).len)(hh:s.getReg .x22=W (params r k.val).height)(kv:s.getReg .x8=W k.val):
 ∃t,Steps signImage s 12 12 t ∧ Low t r k 0 ∧ RegsPreserved changed s t ∧ ∀q,t.getMem q=s.getMem q := by
 let a:=b14f0 s
 let b:=b1504 a
 obtain ⟨ep,count,leaves,tg,hs,ls⟩:=fact₂ r k nk
 have fc:Holds s (shapeFacts r k):=holds_cons ll (holds_cons hh (holds_nil _))
 have ls₁:=b14f0_steps s pc (by trivial)
 have ls₂:=b1504_steps a (pcval s _ fc _ _ ep) (by trivial)
 have fd:Holds a [(.x8,W k.val)]:=holds_cons (show a.getReg .x8=_ from kv) (holds_nil _)
 have cnt:0<Groups.count r k:=(Groups.size r k).2
 have regs:RegsPreserved changed s a:=SymState.regsPreserved (st:=b14f0Sym.res.st) (by decide) s _
 have regs':RegsPreserved changed a b:=SymState.regsPreserved (st:=b1504Sym.res.st) (by decide) a _
 refine ⟨b,ls₁.trans ls₂,?_,fun q h=>(regs' q h).trans (regs q h),fun _=>rfl⟩
 refine ⟨?_,rfl,regval _ _ fd _ _ _ tg,rfl,rfl,rfl,?_,?_,?_⟩
 · rw [if_neg (by omega:0≠Groups.count r k)];rfl
 · exact regval _ _ fc _ _ _ count
 · change s.getReg .x22=W (height r k.val);rw [height,if_neg nk];exact hh
 · exact regval _ _ fc _ _ _ leaves

#print axioms sized
end LowStart
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block Parameters
open F5_2871.Machine.Rv F5_2871.Machine.Base
open Forest.Physical.SignerTop (Facts evaluate Holds holds_cons holds_nil regval pcval)
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
namespace LowStart
theorem run(s:MachineState)(r:Bool)(k:Fin 4)(nk:k.val≠3)(pc:s.pc=0x14c0#64)(rv:s.getReg .x11=rwrd r)
 (kv:s.getReg .x8=W k.val)(ro:rodata s):
 ∃t,Steps signImage s 24 24 t ∧ Low t r k 0 ∧ (∀q∈preserved,t.getReg q=s.getReg q) ∧ ∀q,t.getMem q=s.getMem q:=by
 obtain ⟨a,asq,ap,ar,ak,ah,areg,am⟩:=fetchHeight s r k nk pc rv kv ro
 have aro:rodata a:=fun x lo hi=>(am x).trans (ro x lo hi)
 obtain ⟨b,bsq,bp,bl,bh,breg,bm⟩:=fetchLength a r k nk ap ar ak aro
 have bk: b.getReg .x8=W k.val:=(breg _ (by decide)).trans ((areg _ (by decide)).trans kv)
 obtain ⟨c,csq,low,creg,cm⟩:=sized b r k nk bp bl (bh.trans ah) bk
 exact ⟨c,(asq.trans bsq).trans csq,low,same_core (fun q h=>(creg q h).trans ((breg q h).trans (areg q h))),fun q=>(cm q).trans ((bm q).trans (am q))⟩
end LowStart

theorem low_begin {base s:MachineState}{sk:SecretKey}{p:Position}{k:Fin 4}
    (initial:Input base sk p k)(st:Core base s p k)(lower:k.val≠3)(pc:s.pc=0x14c0#64)
    (rate:s.getReg .x11=if route p then 1#64 else 0#64):
 ∃t,Steps signImage s 24 24 t ∧ Low t (route p) k 0 ∧ Core base t p k ∧ ∀x,t.getMem x=s.getMem x:=by
 obtain ⟨t,run,shape,regs,mem⟩:=LowStart.run s (route p) k lower pc rate st.registers.2.1 (core_rom initial st)
 exact ⟨t,run,shape,st.move regs (fun x _=>mem x),mem⟩
#print axioms low_begin
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
theorem first_begin {base s:MachineState}{p:Position}
 (core:Core base s p 3)(pc:s.pc=0x11e8#64):
 let t:=b11e8 s
 Steps signImage s 8 8 t ∧ First t 0 ∧ Core base t p 3 ∧ ∀x,t.getMem x=s.getMem x:=by
 have reg:RegsPreserved [.x9,.x10,.x18,.x21,.x22,.x23,.x24,.x25] s (b11e8 s):=
   SymState.regsPreserved (st:=b11e8Sym.res.st) (by decide) s _
 exact ⟨b11e8_steps s pc (by trivial),⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
   core.stable reg (by intro q;cases q <;>decide) (fun _=>rfl),fun _=>rfl⟩
theorem deep_begin {base s:MachineState}{p:Position}
 (core:Core base s p 3)(pc:s.pc=0x1344#64)(pool:s.getReg .x9=0x22f000#64):
 let t:=b1344 s
 Steps signImage s 10 10 t ∧ Deep t 0 ∧ Core base t p 3 ∧ ∀x,t.getMem x=s.getMem x:=by
 have reg:RegsPreserved [.x9,.x10,.x18,.x21,.x22,.x23,.x24,.x25,.x27] s (b1344 s):=
   SymState.regsPreserved (st:=b1344Sym.res.st) (by decide) s _
 refine ⟨b1344_steps s pc (by trivial),⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩,
   core.stable reg (by intro q;cases q <;>decide) (fun _=>rfl),fun _=>rfl⟩
 simp only [b1344,Result.toState_getReg,b1344Sym.res,RegFile.get,E.eval,BinOp.eval,pool]
 rfl
#print axioms first_begin
#print axioms deep_begin
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferLower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem run(s:MachineState)(pc:s.pc=0x15a4#64)(j:Fin 46)(r13:s.getReg .x13=BitVec.ofNat 64 (512*j.val))(r18:s.getReg .x18=0x220000#64):
    let t:=b15a4 s
    Steps signImage s 7 10 t ∧ t.pc=0x3d50#64 ∧ t.getReg .x10=0x160000#64 ∧ t.getReg .x11=512#64 ∧
    t.getReg .x12=BitVec.ofNat 64 (0x220000+24*(512*j.val)) ∧ t.getReg .x1=0x15c0#64 ∧
    RegsPreserved [.x1,.x10,.x11,.x12] s t ∧ ∀x:Word,t.getMem x=s.getMem x:=by
  refine ⟨b15a4_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,SymState.regsPreserved (st:=b15a4Sym.res.st) (by decide) s _,fun _=>rfl⟩
  simp only [b15a4,Result.toState_getReg,b15a4Sym.res,RegFile.get,E.eval,BinOp.eval,r13,r18]
  clear r13 r18
  revert j
  decide +kernel
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferLower
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupLower
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev W(n:Nat):Word:=.ofNat 64 n
private theorem fields(k:Fin 4)(lower:k.val≠3)(j:Fin 46):Groups.desc k j.val=⟨512,512*j.val,258*j.val⟩:=by simp [Groups.desc,lower]
theorem run(base s:MachineState)(sk:SecretKey)(p:Position)(k:Fin 4)(lower:k.val≠3)(j:Fin 46)(prior:List Dig)
 (initial:Input base sk p k)(st:Core base s p k)(full:Groups.Full s (route p) k prior (j.val))
 (used:j.val<Groups.count (route p) k)(len:prior.length=258*j.val)(pc:s.pc=0x1520#64)(r23:s.getReg .x23=W j.val)(r25:s.getReg .x25=W (45+256*k.val))(r9:s.getReg .x9=Lower.slot 258)(r27:s.getReg .x27=4096#64)(r18:s.getReg .x18=0x220000#64):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 k.val (treeId p k) b)) 258 (258*j.val)) 3505000
  (fun t ans fee=>GroupDone base s t p k (j.val) prior ans 0x15c0#64 false fee):=by
  let h:=b1550 (b1520 s)
  have desc:=fields k lower j
  obtain ⟨sk0,sk1⟩:=keys initial st
  obtain ⟨headSteps,sitePC,siteInput,siteAddr,siteStop,siteInc,headReg,headMem,bias⟩:=
    HeaderLower.form s sk (treeId p k) pc st.registers.1 st.registers.2.2.1 sk0 sk1 j r23 k r25 r9 r27
  have query:=Lower.hash_loop sk k.val (treeId p k) 258 (258*j.val) 0 h (by decide) sitePC siteInput siteAddr siteStop siteInc
  let body:=SimRun.steps_then headSteps query
  have fullRun:=body.then_steps_var (M:=3500010) (Q:=fun t ans fee=>GroupDone base s t p k (j.val) prior ans 0x15c0#64 false fee)
  apply (fullRun ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t xs fee ⟨cost,done,_,rfl⟩ _
  let u:=b15a4 t
  obtain ⟨go,pcU,rawU,gU,dU,raU,trReg,trMem⟩:=TransferLower.run t done.pc j ((done.regs .x13 (by decide)).trans bias) ((done.regs .x18 (by decide)).trans ((headReg .x18 (by decide)).trans r18))
  have F(x:Word)(hx:retained x):u.getMem x=s.getMem x:=
    (trMem _).trans ((hash_frame h t 258 (by decide) done.frame x hx).trans (from_header s h headMem x hx))
  have R:RegsPreserved (clobbers false) s u:=by
    have checked:∀q:Reg,q∉clobbers false→q∉[.x1,.x10,.x11,.x12] ∧ q∉Lower.temps ∧ q∉[.x10,.x13,.x14,.x15]:=by intro q;cases q <;>decide
    intro q hq;obtain ⟨a,b,c⟩:=checked q hq;exact (trReg q a).trans ((done.regs q b).trans (headReg q c))
  have csafe:∀q:Reg,q∈preserved→q∉clobbers false:=by intro q;cases q <;>decide
  have state:=st.move (fun q hq=>R q (csafe q hq)) (fun x hx=>F x (Or.inl hx))
  have pool:=Groups.keep (Nat.le_of_lt used) full (fun x lo hi=>F x (Or.inr ⟨lo,hi⟩))
  have word(j:Nat)(hj:j<xs.length)(b:Fin 4):u.getMem (tapeLoc j b)=(xs[j]?.getD 0).extractLsb' (64*b.val) 64:=
    (trMem _).trans (by simpa only [Nat.zero_add] using Lower.tape_words t xs 0 done.vals j hj b)
  obtain ⟨nn,cc,v,steps,ns,cs,ok⟩:=decoded (j.val) used prior xs initial state pool (by simpa only [desc] using len)
    (by rw [desc];exact done.length.trans (by decide : 258=physicalCount 512)) word pcU rawU (by simpa only [desc] using gU) (by simpa only [Groups.dest,desc] using dU) 0x15c0#64 raU (by decide)
  refine ⟨_+nn,_+cc,v,by omega,go.trans steps,ok.pc,ok.core,ok.full,?_,fun x hx=>(ok.mem x hx).trans (F x (Or.inl hx)),?_,by rw [desc];exact done.length.trans (by decide : 258=physicalCount 512),?_⟩
  · have sub:∀q:Reg,q∉clobbers false→q∉callerSaved:=by intro q;cases q <;>decide
    intro q hq;exact (ok.regs q (sub q hq)).trans (R q hq)
  · intro no;contradiction
  · rw [done.cost];simp only [ExecCost.add,ORACLE_QUERY_RISCV_CYCLES] <;>omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupLower
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Low
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
def phase(base:MachineState)(p:Position)(k:Fin 4)(s:MachineState)(xs:List Dig)(j:Nat):Prop:=
 Core base s p k ∧ Groups.Full s (route p) k xs j ∧ Low s (route p) k j
private theorem advance(base s:MachineState)(sk:SecretKey)(p:Position)(k:Fin 4)(non:k.val≠3)(prior:List Dig)(j:Nat)(jlim:j<Groups.count (route p) k)
 (initial:Input base sk p k)(start:phase base p k s prior j)(len:prior.length=0+258*j):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 k.val (treeId p k) b)) 258 (0+258*j)) groupSteps
  (fun t ans fee=>phase base p k t (prior++ans) (j+1) ∧ ans.length=258 ∧ fee.cycles≤groupFee):=by
  obtain ⟨core,full,shape⟩:=start
  have sm:=Groups.size (route p) k
  let idx:Fin 46:=⟨j,by omega⟩
  have live:j<Groups.count (route p) k:=by exact jlim
  have ready:=GroupLower.run base s sk p k non idx prior initial core full live (by simpa only [Nat.zero_add] using len)
    (by simpa only [if_neg (Nat.ne_of_lt jlim)] using shape.pc) shape.index shape.tag shape.stop shape.bump shape.pool
  have prep:=ready.then_steps_var (M:=2) (Q:=fun t ans fee=>phase base p k t (prior++ans) (j+1) ∧ ans.length=258 ∧ fee.cycles≤groupFee)
  try simp only [Nat.zero_add]
  apply (prep ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t ans fee h _
  obtain ⟨step,next,reg,mem⟩:=bump_run s t  (route p) k idx shape h.pc h.regs
  have st:=h.core.stable reg (by intro q;cases q <;>decide) mem
  have held:=Groups.keep (Nat.succ_le_of_lt live) h.full (fun x _ _=>mem x)
  have size:physicalCount (Groups.desc k j).size=258:=by
    simp only [Groups.desc,if_neg non];decide
  have time:=h.cycles
  refine ⟨2,2,_,le_rfl,step,⟨st,?_,next⟩,h.len.trans size,by change fee.cycles+2≤groupFee;unfold groupFee;omega⟩
  simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using held

theorem all_groups(base s:MachineState)(sk:SecretKey)(p:Position)(k:Fin 4)(non:k.val≠3)(prior:List Dig)(initial:Input base sk p k)
 (inside:phase base p k s prior 0)(len:prior.length=0):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 k.val (treeId p k) b)) (258*(Groups.count (route p) k)) 0)
   (groupSteps*(Groups.count (route p) k)) (fun t xs fee=>phase base p k t (prior++xs) (Groups.count (route p) k) ∧ xs.length=258*(Groups.count (route p) k) ∧ fee.cycles≤groupFee*(Groups.count (route p) k)):=by
  exact repeat_groups _ _ 0 258 (Groups.count (route p) k) (fun t ys j jh stage l=>advance base t sk p k non ys j jh initial stage l)
    s prior inside len _ le_rfl
#print axioms all_groups
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Low
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferTopDeep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem run(s:MachineState)(pc:s.pc=0x13ec#64)(j:Fin 7)(r13:s.getReg .x13=BitVec.ofNat 64 (512*j.val))(r18:s.getReg .x18=24#64)(r27:s.getReg .x27=0x22f420#64):
    let t:=b13ec s
    Steps signImage s 6 9 t ∧ t.pc=0x3d50#64 ∧ t.getReg .x10=0x160000#64 ∧ t.getReg .x11=512#64 ∧
    t.getReg .x12=BitVec.ofNat 64 (0x220000+24*(2604+512*j.val)) ∧ t.getReg .x1=0x1404#64 ∧
    RegsPreserved [.x1,.x10,.x11,.x12] s t ∧ ∀x:Word,t.getMem x=s.getMem x:=by
  refine ⟨b13ec_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,SymState.regsPreserved (st:=b13ecSym.res.st) (by decide) s _,fun _=>rfl⟩
  simp only [b13ec,Result.toState_getReg,b13ecSym.res,RegFile.get,E.eval,BinOp.eval,r13,r18,r27]
  clear r13 r18 r27
  revert j
  decide +kernel
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferTopDeep
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopDeep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev W(n:Nat):Word:=.ofNat 64 n
private theorem fields(j:Fin 7):Groups.desc (3:Fin 4) (6+j.val)=⟨512,2604+512*j.val,1314+258*j.val⟩:=by decide +revert +kernel
theorem run(base s:MachineState)(sk:SecretKey)(p:Position)(j:Fin 7)(prior:List Dig)
 (initial:Input base sk p (3:Fin 4))(st:Core base s p (3:Fin 4))(full:Groups.Full s (route p) (3:Fin 4) prior (6+j.val))
 (used:6+j.val<Groups.count (route p) (3:Fin 4))(len:prior.length=1314+258*j.val)(pc:s.pc=0x136c#64)(r21:s.getReg .x21=W j.val)(r22:s.getReg .x22=0x102000#64)(r23:s.getReg .x23=0x52232d#64)(r25:s.getReg .x25=TopDeep.slot 258)(r24:s.getReg .x24=4096#64)(r18:s.getReg .x18=24#64)(r27:s.getReg .x27=0x22f420#64):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 3 (treeId p (3:Fin 4)) b)) 258 (1314+258*j.val)) 3505000
  (fun t ans fee=>GroupDone base s t p (3:Fin 4) (6+j.val) prior ans 0x1404#64 false fee):=by
  let h:=b139c (b136c s)
  have desc:=fields j
  obtain ⟨sk0,sk1⟩:=keys initial st
  obtain ⟨headSteps,sitePC,siteInput,siteAddr,siteStop,siteInc,headReg,headMem,bias⟩:=
    HeaderTopDeep.form s sk (treeId p (3:Fin 4)) pc st.registers.1 st.registers.2.2.1 sk0 sk1 j r21 r22 r23 r25 r24
  have query:=TopDeep.hash_loop sk 3 (treeId p (3:Fin 4)) 258 (1314+258*j.val) 0 h (by decide) sitePC siteInput siteAddr siteStop siteInc
  let body:=SimRun.steps_then headSteps query
  have fullRun:=body.then_steps_var (M:=3500010) (Q:=fun t ans fee=>GroupDone base s t p (3:Fin 4) (6+j.val) prior ans 0x1404#64 false fee)
  apply (fullRun ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t xs fee ⟨cost,done,_,rfl⟩ _
  let u:=b13ec t
  obtain ⟨go,pcU,rawU,gU,dU,raU,trReg,trMem⟩:=TransferTopDeep.run t done.pc j ((done.regs .x13 (by decide)).trans bias) ((done.regs .x18 (by decide)).trans ((headReg .x18 (by decide)).trans r18)) ((done.regs .x27 (by decide)).trans ((headReg .x27 (by decide)).trans r27))
  have F(x:Word)(hx:retained x):u.getMem x=s.getMem x:=
    (trMem _).trans ((hash_frame h t 258 (by decide) done.frame x hx).trans (from_header s h headMem x hx))
  have R:RegsPreserved (clobbers false) s u:=by
    have checked:∀q:Reg,q∉clobbers false→q∉[.x1,.x10,.x11,.x12] ∧ q∉TopDeep.temps ∧ q∉[.x10,.x13,.x14,.x15]:=by intro q;cases q <;>decide
    intro q hq;obtain ⟨a,b,c⟩:=checked q hq;exact (trReg q a).trans ((done.regs q b).trans (headReg q c))
  have csafe:∀q:Reg,q∈preserved→q∉clobbers false:=by intro q;cases q <;>decide
  have state:=st.move (fun q hq=>R q (csafe q hq)) (fun x hx=>F x (Or.inl hx))
  have pool:=Groups.keep (Nat.le_of_lt used) full (fun x lo hi=>F x (Or.inr ⟨lo,hi⟩))
  have word(j:Nat)(hj:j<xs.length)(b:Fin 4):u.getMem (tapeLoc j b)=(xs[j]?.getD 0).extractLsb' (64*b.val) 64:=
    (trMem _).trans (by simpa only [Nat.zero_add] using TopDeep.tape_words t xs 0 done.vals j hj b)
  obtain ⟨nn,cc,v,steps,ns,cs,ok⟩:=decoded (6+j.val) used prior xs initial state pool (by simpa only [desc] using len)
    (by rw [desc];exact done.length.trans (by decide : 258=physicalCount 512)) word pcU rawU (by simpa only [desc] using gU) (by simpa only [Groups.dest,desc] using dU) 0x1404#64 raU (by decide)
  refine ⟨_+nn,_+cc,v,by omega,go.trans steps,ok.pc,ok.core,ok.full,?_,fun x hx=>(ok.mem x hx).trans (F x (Or.inl hx)),?_,by rw [desc];exact done.length.trans (by decide : 258=physicalCount 512),?_⟩
  · have sub:∀q:Reg,q∉clobbers false→q∉callerSaved:=by intro q;cases q <;>decide
    intro q hq;exact (ok.regs q (sub q hq)).trans (R q hq)
  · intro no;contradiction
  · rw [done.cost];simp only [ExecCost.add,ORACLE_QUERY_RISCV_CYCLES] <;>omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopDeep
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
def phase(base:MachineState)(p:Position)(s:MachineState)(xs:List Dig)(j:Nat):Prop:=
 Core base s p (3:Fin 4) ∧ Groups.Full s (route p) (3:Fin 4) xs (6+j) ∧ Deep s j
private theorem advance(base s:MachineState)(sk:SecretKey)(p:Position)(prior:List Dig)(j:Nat)(jlim:j<7)
 (initial:Input base sk p (3:Fin 4))(start:phase base p  s prior j)(len:prior.length=1314+258*j):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 3 (treeId p (3:Fin 4)) b)) 258 (1314+258*j)) groupSteps
  (fun t ans fee=>phase base p  t (prior++ans) (j+1) ∧ ans.length=258 ∧ fee.cycles≤groupFee):=by
  obtain ⟨core,full,shape⟩:=start
  have sm:=Groups.size (route p) (3:Fin 4)
  let idx:Fin 7:=⟨j,by omega⟩
  have live:(6+j)<Groups.count (route p) (3:Fin 4):=by change _<14;omega
  have ready:=GroupTopDeep.run base s sk p  idx prior initial core full live (by simpa only [Nat.zero_add] using len)
    (by simpa only [if_neg (Nat.ne_of_lt jlim)] using shape.pc) shape.index shape.factor shape.tag shape.stop shape.bump shape.stride shape.pool
  have prep:=ready.then_steps_var (M:=2) (Q:=fun t ans fee=>phase base p  t (prior++ans) (j+1) ∧ ans.length=258 ∧ fee.cycles≤groupFee)
  try simp only [Nat.zero_add]
  apply (prep ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t ans fee h _
  obtain ⟨step,next,reg,mem⟩:=bump_run s t  idx shape h.pc h.regs
  have st:=h.core.stable reg (by intro q;cases q <;>decide) mem
  have held:=Groups.keep (Nat.succ_le_of_lt live) h.full (fun x _ _=>mem x)
  have size:physicalCount (Groups.desc (3:Fin 4) (6+j)).size=258:=by
    have all:∀u:Fin 7,physicalCount (Groups.desc (3:Fin 4) (6+u.val)).size=258:=by decide +kernel
    exact all idx
  have time:=h.cycles
  refine ⟨2,2,_,le_rfl,step,⟨st,?_,next⟩,h.len.trans size,by change fee.cycles+2≤groupFee;unfold groupFee;omega⟩
  simpa only [Nat.succ_eq_add_one,Nat.add_assoc] using held

theorem all_groups(base s:MachineState)(sk:SecretKey)(p:Position)(prior:List Dig)(initial:Input base sk p (3:Fin 4))
 (inside:phase base p  s prior 0)(len:prior.length=1314):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 3 (treeId p (3:Fin 4)) b)) (258*(7)) 1314)
   (groupSteps*(7)) (fun t xs fee=>phase base p  t (prior++xs) (7) ∧ xs.length=258*(7) ∧ fee.cycles≤groupFee*(7)):=by
  exact repeat_groups _ _ 1314 258 (7) (fun t ys j jh stage l=>advance base t sk p  ys j jh initial stage l)
    s prior inside len _ le_rfl
#print axioms all_groups
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Deep
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferTopFirst
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem run(s:MachineState)(pc:s.pc=0x1288#64)(j:Fin 5)(r13:s.getReg .x13=BitVec.ofNat 64 (512*j.val))(r25:s.getReg .x25=24#64)(r9:s.getReg .x9=0x220000#64):
    let t:=b1288 s
    Steps signImage s 6 9 t ∧ t.pc=0x3d50#64 ∧ t.getReg .x10=0x160000#64 ∧ t.getReg .x11=512#64 ∧
    t.getReg .x12=BitVec.ofNat 64 (0x220000+24*(512*j.val)) ∧ t.getReg .x1=0x12a0#64 ∧
    RegsPreserved [.x1,.x10,.x11,.x12] s t ∧ ∀x:Word,t.getMem x=s.getMem x:=by
  refine ⟨b1288_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,SymState.regsPreserved (st:=b1288Sym.res.st) (by decide) s _,fun _=>rfl⟩
  simp only [b1288,Result.toState_getReg,b1288Sym.res,RegFile.get,E.eval,BinOp.eval,r13,r25,r9]
  clear r13 r25 r9
  revert j
  decide +kernel
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferTopFirst
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopFirst
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev W(n:Nat):Word:=.ofNat 64 n
private theorem fields(j:Fin 5):Groups.desc (3:Fin 4) (j.val)=⟨512,512*j.val,258*j.val⟩:=by decide +revert +kernel
theorem run(base s:MachineState)(sk:SecretKey)(p:Position)(j:Fin 5)(prior:List Dig)
 (initial:Input base sk p (3:Fin 4))(st:Core base s p (3:Fin 4))(full:Groups.Full s (route p) (3:Fin 4) prior (j.val))
 (used:j.val<Groups.count (route p) (3:Fin 4))(len:prior.length=258*j.val)(pc:s.pc=0x1208#64)(r21:s.getReg .x21=W j.val)(r22:s.getReg .x22=0x102000#64)(r24:s.getReg .x24=TopFirst.slot 258)(r23:s.getReg .x23=4096#64)(r25:s.getReg .x25=24#64)(r9:s.getReg .x9=0x220000#64):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 3 (treeId p (3:Fin 4)) b)) 258 (258*j.val)) 3505000
  (fun t ans fee=>GroupDone base s t p (3:Fin 4) (j.val) prior ans 0x12a0#64 false fee):=by
  let h:=b1238 (b1208 s)
  have desc:=fields j
  obtain ⟨sk0,sk1⟩:=keys initial st
  obtain ⟨headSteps,sitePC,siteInput,siteAddr,siteStop,siteInc,headReg,headMem,bias⟩:=
    HeaderTopFirst.form s sk (treeId p (3:Fin 4)) pc st.registers.1 st.registers.2.2.1 sk0 sk1 j r21 r22 r24 r23
  have query:=TopFirst.hash_loop sk 3 (treeId p (3:Fin 4)) 258 (258*j.val) 0 h (by decide) sitePC siteInput siteAddr siteStop siteInc
  let body:=SimRun.steps_then headSteps query
  have fullRun:=body.then_steps_var (M:=3500010) (Q:=fun t ans fee=>GroupDone base s t p (3:Fin 4) (j.val) prior ans 0x12a0#64 false fee)
  apply (fullRun ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t xs fee ⟨cost,done,_,rfl⟩ _
  let u:=b1288 t
  obtain ⟨go,pcU,rawU,gU,dU,raU,trReg,trMem⟩:=TransferTopFirst.run t done.pc j ((done.regs .x13 (by decide)).trans bias) ((done.regs .x25 (by decide)).trans ((headReg .x25 (by decide)).trans r25)) ((done.regs .x9 (by decide)).trans ((headReg .x9 (by decide)).trans r9))
  have F(x:Word)(hx:retained x):u.getMem x=s.getMem x:=
    (trMem _).trans ((hash_frame h t 258 (by decide) done.frame x hx).trans (from_header s h headMem x hx))
  have R:RegsPreserved (clobbers false) s u:=by
    have checked:∀q:Reg,q∉clobbers false→q∉[.x1,.x10,.x11,.x12] ∧ q∉TopFirst.temps ∧ q∉[.x10,.x13,.x14,.x15]:=by intro q;cases q <;>decide
    intro q hq;obtain ⟨a,b,c⟩:=checked q hq;exact (trReg q a).trans ((done.regs q b).trans (headReg q c))
  have csafe:∀q:Reg,q∈preserved→q∉clobbers false:=by intro q;cases q <;>decide
  have state:=st.move (fun q hq=>R q (csafe q hq)) (fun x hx=>F x (Or.inl hx))
  have pool:=Groups.keep (Nat.le_of_lt used) full (fun x lo hi=>F x (Or.inr ⟨lo,hi⟩))
  have word(j:Nat)(hj:j<xs.length)(b:Fin 4):u.getMem (tapeLoc j b)=(xs[j]?.getD 0).extractLsb' (64*b.val) 64:=
    (trMem _).trans (by simpa only [Nat.zero_add] using TopFirst.tape_words t xs 0 done.vals j hj b)
  obtain ⟨nn,cc,v,steps,ns,cs,ok⟩:=decoded (j.val) used prior xs initial state pool (by simpa only [desc] using len)
    (by rw [desc];exact done.length.trans (by decide : 258=physicalCount 512)) word pcU rawU (by simpa only [desc] using gU) (by simpa only [Groups.dest,desc] using dU) 0x12a0#64 raU (by decide)
  refine ⟨_+nn,_+cc,v,by omega,go.trans steps,ok.pc,ok.core,ok.full,?_,fun x hx=>(ok.mem x hx).trans (F x (Or.inl hx)),?_,by rw [desc];exact done.length.trans (by decide : 258=physicalCount 512),?_⟩
  · have sub:∀q:Reg,q∉clobbers false→q∉callerSaved:=by intro q;cases q <;>decide
    intro q hq;exact (ok.regs q (sub q hq)).trans (R q hq)
  · intro no;contradiction
  · rw [done.cost];simp only [ExecCost.add,ORACLE_QUERY_RISCV_CYCLES] <;>omega
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.GroupTopFirst
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.First
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
def phase(base:MachineState)(p:Position)(s:MachineState)(xs:List Dig)(j:Nat):Prop:=
 Core base s p (3:Fin 4) ∧ Groups.Full s (route p) (3:Fin 4) xs j ∧ First s j
private theorem advance(base s:MachineState)(sk:SecretKey)(p:Position)(prior:List Dig)(j:Nat)(jlim:j<5)
 (initial:Input base sk p (3:Fin 4))(start:phase base p  s prior j)(len:prior.length=0+258*j):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 3 (treeId p (3:Fin 4)) b)) 258 (0+258*j)) groupSteps
  (fun t ans fee=>phase base p  t (prior++ans) (j+1) ∧ ans.length=258 ∧ fee.cycles≤groupFee):=by
  obtain ⟨core,full,shape⟩:=start
  have sm:=Groups.size (route p) (3:Fin 4)
  let idx:Fin 5:=⟨j,by omega⟩
  have live:j<Groups.count (route p) (3:Fin 4):=by change _<14;omega
  have ready:=GroupTopFirst.run base s sk p  idx prior initial core full live (by simpa only [Nat.zero_add] using len)
    (by simpa only [if_neg (Nat.ne_of_lt jlim)] using shape.pc) shape.index shape.factor shape.stop shape.bump shape.stride shape.pool
  have prep:=ready.then_steps_var (M:=2) (Q:=fun t ans fee=>phase base p  t (prior++ans) (j+1) ∧ ans.length=258 ∧ fee.cycles≤groupFee)
  simp only [Nat.zero_add]
  apply (prep ?_).conseq (by decide) (fun _ _ _ a _=>a)
  rintro t ans fee h _
  obtain ⟨step,next,reg,mem⟩:=bump_run s t  idx shape h.pc h.regs
  have st:=h.core.stable reg (by intro q;cases q <;>decide) mem
  have held:=Groups.keep (Nat.succ_le_of_lt live) h.full (fun x _ _=>mem x)
  have size:physicalCount (Groups.desc (3:Fin 4) j).size=258:=by
    have all:∀u:Fin 5,physicalCount (Groups.desc (3:Fin 4) (u.val)).size=258:=by decide +kernel
    exact all idx
  have time:=h.cycles
  refine ⟨2,2,_,le_rfl,step,⟨st,?_,next⟩,h.len.trans size,by change fee.cycles+2≤groupFee;unfold groupFee;omega⟩
  simpa only [Nat.add_assoc] using held

theorem all_groups(base s:MachineState)(sk:SecretKey)(p:Position)(prior:List Dig)(initial:Input base sk p (3:Fin 4))
 (inside:phase base p  s prior 0)(len:prior.length=0):
 SimRun signImage s (batch (fun b=>ask (privateQuery sk 45 3 (treeId p (3:Fin 4)) b)) (258*(5)) 0)
   (groupSteps*(5)) (fun t xs fee=>phase base p  t (prior++xs) (5) ∧ xs.length=258*(5) ∧ fee.cycles≤groupFee*(5)):=by
  exact repeat_groups _ _ 0 258 (5) (fun t ys j jh stage l=>advance base t sk p  ys j jh initial stage l)
    s prior inside len _ le_rfl
#print axioms all_groups
end ShrincsGolfCandidate.Caps2833.Signer.Stage.First
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferTopTail296
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
theorem run(s:MachineState)(pc:s.pc=0x1494#64):
    let t:=b1494 s
    Steps signImage s 6 6 t ∧ t.pc=0x3d50#64 ∧ t.getReg .x10=0x160000#64 ∧ t.getReg .x11=296#64 ∧
    t.getReg .x12=BitVec.ofNat 64 (0x220000+24*(6188)) ∧ t.getReg .x1=0x14ac#64 ∧
    RegsPreserved [.x1,.x10,.x11,.x12] s t ∧ ∀x:Word,t.getMem x=s.getMem x:=by
  refine ⟨b1494_steps s pc (by trivial),rfl,rfl,rfl,?_,rfl,SymState.regsPreserved (st:=b1494Sym.res.st) (by decide) s _,fun _=>rfl⟩
  rfl
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.Stage.TransferTopTail296
end
