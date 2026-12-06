import ShrincsGolfCandidate.Caps2833.Signer.SignReadOnly
import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Signer.RankArithmetic
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnLoop
import ShrincsGolfCandidate.Caps2833.Signer.GrindIngress
import ShrincsGolfCandidate.Caps2833.Signer.CopyRegisters
import ShrincsGolfCandidate.Caps2833.Signer.DigestCap
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafLength
import ShrincsGolfCandidate.Caps2833.Signer.CopyHead

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.UnrankCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical WotsRank.Machine
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev sp : Word := 0xdffe70#64
abbrev scratch : Word := 0xdffdf0#64
abbrev buf : Word := 0xdfff58#64

theorem caller (s : MachineState) (p:s.pc=0x1ce8#64) (ss:s.getReg .x2=sp) (r : Bool) (k : Fin 4)
    (layer:s.getReg .x13=BitVec.ofNat 64 (LayerContract.index r k)) :
    Steps signImage s 6 6 (b1ce8 s) ∧ (b1ce8 s).pc=0x1e54#64 ∧ (b1ce8 s).getReg .x1=0x1d00#64 ∧
    (b1ce8 s).getReg .x10=BitVec.ofNat 64 (LayerContract.index r k) ∧ (b1ce8 s).getReg .x13=buf ∧
    (b1ce8 s).getMem (sp+8)=s.getReg .x1 ∧ (∀x,x≠sp+8 → (b1ce8 s).getMem x=s.getMem x) := by
  refine ⟨b1ce8_steps s p ?_,rfl,rfl,?_,?_,?_,?_⟩
  · simp [Result.obligs,b1ce8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;> decide
  · simp only [b1ce8,Result.toState_getReg,b1ce8Sym.res,E.eval,BinOp.eval,RegFile.get,layer]
    cases r <;> fin_cases k <;> decide +kernel
  · change s.getReg .x2+232#64=_;rw [ss];rfl
  · simp [b1ce8,Result.toState_getMem,b1ce8Sym.res,memEval,Addr.eval,E.eval,ss,sp]
  · intro x hx;change x≠sp+8#64 at hx
    simp [b1ce8,Result.toState_getMem,b1ce8Sym.res,memEval,Addr.eval,E.eval,ss,hx]

theorem finiteBuffer (r : Bool) (k : Fin 4) : OutputBuffer true scratch buf (params r k.val).len := by
  obtain ⟨_,cap,_,_,len⟩:=LayerContract.bounds r k
  rw [len] at cap
  exact ⟨by unfold Within;decide,.trans (Nat.add_le_add_left cap _) (by decide),Or.inl (by decide)⟩

theorem execute (s : MachineState) (p:s.pc=0x1ce8#64) (ss:s.getReg .x2=sp) (ro:rodata s) (r : Bool) (k : Fin 4)
    (layer:s.getReg .x13=BitVec.ofNat 64 (LayerContract.index r k)) (rank : Nat)
    (value:RankArithmetic.value (s.getReg .x11) (s.getReg .x12)=rank) (small:rank<(params r k.val).words) :
    let z:=params r k.val
    ∃n c t,n≤73+909*z.len ∧ c≤82+939*z.len ∧ Steps signImage s n c t ∧ t.pc=0x1d00#64 ∧
      (∀i,i<z.len→t.getByte (byteAt buf i)=BitVec.ofNat 8 (Logical.digits z rank i)) ∧
      (∀x,x≠sp+8 →(∀j,j<128→j%8=0→x≠byteAt scratch j)→FrameOutside alignToDword buf 0 z.len x→t.getMem x=s.getMem x) ∧
      t.getReg .x2=sp ∧ (∀i:Fin 13,t.getReg (savedReg i)=(b1ce8 s).getReg (savedReg i)) := by
  dsimp only
  let u:=b1ce8 s
  obtain ⟨step,enter,link,arg,bptr,_,keep⟩:=caller s p ss r k layer
  have table:rodata u:=by
    intro x hx all;apply (keep x ?_).trans (ro x hx all)
    intro eq;rw [sign_dataBase,eq] at hx;exact absurd hx (by decide)
  have st:u.getReg .x2=scratch+128:=ss
  have ranked:SignSearchBranch.rank u=rank:=by
    change (s.getReg .x12).toNat*2^64+(s.getReg .x11).toNat=_
    simpa only [RankArithmetic.value,Nat.mul_comm,Nat.add_comm] using value
  obtain ⟨n,c,t,sn,sc,body,back,bytes,mem,r2,_,_,saved⟩:=SignUnrankABI.run u enter (rodata_loaded u table) r k scratch buf rank
    ranked small arg bptr st (finiteBuffer r k) (by decide) (by rw [link];decide)
  exact ⟨6+n,6+c,t,by omega,by omega,step.trans body,back.trans link,bytes,fun x a b e=>(mem x b e).trans (keep x a),r2.trans ss,saved⟩
#check execute
end ShrincsGolfCandidate.Caps2833.Signer.UnrankCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
private theorem final_count(s:MachineState)(r:Bool)(k:Fin 4)(dur:s.getReg .x1=W (fuel r k)):
  (done s).getReg .x1=W (fuel r k) ∧ (done s).getReg .x6=W (fuel r k):=by
  refine ⟨dur,?_⟩
  change (wordResult .add ((s.getReg .x1).truncate 32) ((if (s.getReg .x1).ult 1#64 then 1#64 else 0#64).truncate 32)).signExtend 64=_
  rw [dur];cases r <;>fin_cases k <;>decide +kernel

theorem side_regs(s:MachineState)(p:Logical.Position)(k:Fin 4)(child:Dig)(pc:s.pc=0x1ba0#64)
    (adr:s.getReg .x13=bSlot (route p) k)(rom:rodata s)(ct:Constants s p k child):
  let t:=ingress s
  t.getReg .x1=W (fuel (route p) k) ∧ t.getReg .x6=W (fuel (route p) k) ∧
  t.getReg .x13=W (WotsRank.Machine.LayerContract.index (route p) k) ∧ t.getReg .x18=W (36+256*k.val):=by
  let r:=route p
  have dur:=(scale s r k pc adr rom).2.2.2.1
  obtain ⟨d,f⟩:=final_count (branch s) r k dur
  refine ⟨d,f,?_,?_⟩
  · change s.getReg .x20 ||| s.getMem (s.getReg .x2+24#64)=_
    rw [ct.stack,ct.layer,ct.flag]
    change W k.val ||| routeBits r=W (WotsRank.Machine.LayerContract.index r k)
    cases r <;>fin_cases k <;>decide +kernel
  · change s.getMem (s.getReg .x2+120#64)=_;rw [ct.stack,ct.salt]
#print axioms side_regs
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
structure Input(s:MachineState)(p:Logical.Position)(k:Fin 4)(child:Dig):Prop where
 pc:s.pc=0x1ae4#64
 ptr:Pointers s (route p) k
 constants:Constants s p k child
 quota:s.getMem (sp+40#64)=0x11ba0#64
 bptr:s.getMem (sp+32#64)=rowBase BOUND_offset (route p)
 rom:rodata s
abbrev elsewhere(k:Fin 4)(x:Word):Prop:=x≠store k ∧ x≠store k+8#64
theorem different(k:Fin 4)(x:Word)(h:0x20000≤x.toNat):elsewhere k x:=by
  constructor <;>intro he <;>rw [he] at h <;>fin_cases k <;>contradiction
private theorem transferred {s t:MachineState}{p:Logical.Position}{k:Fin 4}{a:Nat}{child:Dig}
    (b:Ready s t (route p) k a)(ct:Constants s p k child):Constants t p k child:=by
  have up(y:Word)(above:0x20000≤y.toNat):t.getMem y=s.getMem y:=by
    obtain ⟨x1,x2⟩:=different k y above;exact b.frame y x1 x2
  exact ⟨(b.regs .x2 (by decide)).trans ct.stack,(b.regs .x20 (by decide)).trans ct.layer,
    (up _ (by decide)).trans ct.flag,(up _ (by decide)).trans ct.rows,(up _ (by decide)).trans ct.salt,
    (b.regs .x18 (by decide)).trans ct.leaf,(b.regs .x9 (by decide)).trans ct.tree,
    ⟨(up _ (by decide)).trans ct.msg.limb0,(up _ (by decide)).trans ct.msg.limb1,(up _ (by decide)).trans ct.msg.limb2,(up _ (by decide)).trans ct.msg.limb3⟩,
    (b.regs .x24 (by decide)).trans ct.prj,(b.regs .x25 (by decide)).trans ct.mul⟩

abbrev changes:List Reg:=LimbDivision.replaced++clob
structure Started(s t:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(child:Dig)(bl bh:Word):Prop where
 loop:Digest.LoopHead t p k child bl bh 0 (fuel (route p) k)
 value:RankArithmetic.value bl bh=a%(params (route p) k.val).divisor*(params (route p) k.val).words
 regs:RegsPreserved changes s t
 frame:∀x,elsewhere k x→t.getMem x=s.getMem x
 low:t.getMem (store k)=W (a/(params (route p) k.val).divisor)
 high:t.getMem (store k+8#64)=W (a/(params (route p) k.val).divisor/2^64)
 loAddr:t.getReg .x23=W (Heap.firstSlot (route p) k)
 unit:t.getReg .x31=W (params (route p) k.val).block
 maxSlot:t.getReg .x1=W (fuel (route p) k)
 count:t.getReg .x6=W (fuel (route p) k)
 index:t.getReg .x13=W (WotsRank.Machine.LayerContract.index (route p) k)
 tweak:t.getReg .x18=W (36+256*k.val)
theorem stage (s:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(child:Dig)(os:List Nat)
    (small:a<2^128)(args:Input s p k child)(record:Heap.material s (Heap.firstSlot (route p) k) (a::os)):
    ∃t lo hi,Steps signImage s 77 116 t ∧ Started s t p k a child lo hi:=by
  let r:=route p
  let d:=(params r k.val).divisor
  let mid:=bound s
  obtain ⟨one,w⟩:=loaded s args.pc r k a small args.ptr args.rom record.1 args.constants.layer args.quota
  have ct:=transferred w args.constants
  have ro:rodata mid:=by
    intro x h b
    have hi:0x20000≤x.toNat:=by rw [sign_dataBase] at h;omega
    obtain ⟨l,u⟩:=different k x hi;exact (w.frame x l u).trans (args.rom x h b)
  have adr:mid.getReg .x13=bSlot r k:=by rw [w.next,args.bptr,args.ptr.k];exact (bound_add r k).1
  obtain ⟨two,head,v,rg,mem,b⟩:=begin_run mid p k a child small w.pc adr ro ct w.input w.den w.digit w.mask
  obtain ⟨mx,cnt,idx,tweak⟩:=side_regs mid p k child w.pc adr ro ct
  have keep:RegsPreserved changes s (ingress mid):=by
    intro q h; have hs:q∉LimbDivision.replaced ∧ q∉clob:=by simpa only [changes,List.mem_append,not_or] using h
    exact (rg q hs.2).trans (w.regs q hs.1)
  exact ⟨_,_,_,one.trans two,head,v,keep,fun x h=>(mem x).trans (w.frame x h.1 h.2),
    (mem _).trans w.low,(mem _).trans w.high,(rg .x23 (by decide)).trans w.head,b,mx,cnt,idx,tweak⟩
#print axioms stage
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev outside(s:Word):Prop:=s.toNat<(Digest.stack+200).toNat ∨ (Digest.stack+296).toNat≤s.toNat
structure Search(s t:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(os:List Nat)(paths:List (List Nat))(o:Option Opening):Prop where
 finish:Digest.endOfSearch t (params (route p) k.val) paths a os (fuel (route p) k) o
 inside:Digest.within (fuel (route p) k) o
 rank:Digest.rankValid t (params (route p) k.val) o
 regs:RegsPreserved (changes++Digest.stepTemps) s t
 mem(x:Word)(div:elsewhere k x)(loop:outside x):t.getMem x=s.getMem x
 low:t.getMem (store k)=W (a/(params (route p) k.val).divisor)
 high:t.getMem (store k+8#64)=W (a/(params (route p) k.val).divisor/2^64)
 loAddr:t.getReg .x23=W (Heap.firstSlot (route p) k)
 unit:t.getReg .x31=W (params (route p) k.val).block
 maxSlot:t.getReg .x1=W (fuel (route p) k)
 count:t.getReg .x6=W (fuel (route p) k)
 index:t.getReg .x13=W (WotsRank.Machine.LayerContract.index (route p) k)
 tweak:t.getReg .x18=W (36+256*k.val)
abbrev cycles(r:Bool)(k:Fin 4):=116+(53+ORACLE_QUERY_RISCV_CYCLES)*fuel r k

theorem physical(s:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(os:List Nat)(paths:List (List Nat))(child:Dig)
    (small:a<2^128)(args:Input s p k child)(record:Heap.material s (Heap.firstSlot (route p) k) (a::os)):
    SimRun signImage s (grindProgram p k child a os paths ((params (route p) k.val).block*183) 0)
      (77+42*fuel (route p) k) (fun u o c=>Search s u p k a os paths o ∧ c.cycles≤cycles (route p) k) :=by
  let r:=route p
  let n:=fuel r k
  obtain ⟨t,lo,hi,go,b⟩:=stage s p k a child os small args record
  have sm:0+n<2^31:=by simpa only [Nat.zero_add] using (limits r k).2.1
  have walk:=Digest.search_capped t p k child a os paths lo hi 0 n b.loop b.value sm
  rw [Nat.mul_comm (params (route p) k.val).block 183]
  apply (SimRun.steps_then go walk).conseq (m₂:=77+42*n) le_rfl
  rintro u o cost ⟨c,⟨⟨endp,side,rank,inside⟩,cy,bl,ca⟩,_,rfl⟩ _
  simp only [Nat.zero_add] at endp inside
  have qr:RegsPreserved (changes++Digest.stepTemps) s u:=by
    intro q h; have hs:q∉changes ∧ q∉Digest.stepTemps:=by simpa only [List.mem_append,not_or] using h
    exact (side.regs _ hs.2).trans (b.regs _ hs.1)
  have no(k:Fin 4):outside (store k) ∧ outside (store k+8#64):=by fin_cases k <;>decide
  exact ⟨⟨endp,inside,rank,qr,fun x d w=>(side.mem x w).trans (b.frame x d),
    (side.mem _ (no k).1).trans b.low,(side.mem _ (no k).2).trans b.high,
    (side.regs _ (by decide)).trans b.loAddr,(side.regs _ (by decide)).trans b.unit,
    (side.regs _ (by decide)).trans b.maxSlot,(side.regs _ (by decide)).trans b.count,
    (side.regs _ (by decide)).trans b.index,(side.regs _ (by decide)).trans b.tweak⟩,
    by change 116+c.cycles≤116+_;exact Nat.add_le_add_left cy _⟩
#print axioms physical
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev noAnswer (s:MachineState):=b1ce4 (b1cdc (b1cc8 s))
theorem exhausted(s:MachineState)(pc:s.pc=0x1cc8#64)(ss:s.getReg .x2=sp)(same:s.getReg .x6=s.getReg .x1):
  Steps signImage s 6 6 (noAnswer s) ∧ (noAnswer s).pc=0x1e08#64 ∧ (noAnswer s).getReg .x2=sp ∧
  (∀x,(noAnswer s).getMem x=s.getMem x):=by
  let t:=b1cc8 s
  have one:=b1cc8_steps s pc (by simp [Result.obligs,b1cc8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ss,sp] <;>decide)
  have st:t.getReg .x2=sp:=ss
  have two:=b1cdc_steps t rfl (by simp [Result.obligs,b1cdcSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,sp] <;>decide)
  have mid:(b1cdc t).pc=0x1ce4#64:=by
    change (if s.getReg .x6 != s.getReg .x1 then _ else _)=_;rw [same];simp [E.eval]
  exact ⟨(one.trans two).trans (b1ce4_steps _ mid (by trivial)),rfl,ss,fun _=>rfl⟩
#print axioms exhausted
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.UnrankCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical WotsRank.Machine
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev outsideArea(a:Word):Prop:=(a.toNat<0xdffdf0 ∨ 0xdffe70≤a.toNat) ∧ (a.toNat<0xdfff58 ∨ 0xdfff70≤a.toNat)
abbrev untouched(a:Word):Prop:=a≠sp+8#64 ∧ outsideArea a
theorem avoids(a:Word)(h:outsideArea a):
  (∀j,j<128→j%8=0→a≠byteAt scratch j) ∧
  (∀j:Fin 23,a≠alignToDword (byteAt buf j.val)):=by
  constructor
  · intro j hj _ eq
    have v:(byteAt scratch j).toNat=0xdffdf0+j:=by
      change ((0xdffdf0+j%2^64)%2^64)=_;omega
    have b:=h.1;rw [eq,v] at b;omega
  · intro j eq
    have good:∀i:Fin 23,0xdfff58≤(alignToDword (byteAt buf i.val)).toNat ∧ (alignToDword (byteAt buf i.val)).toNat<0xdfff70:=by decide +kernel
    have g:=good j;have b:=h.2;rw [eq] at b;omega

theorem outside_of(r:Bool)(k:Fin 4)(a:Word)(outside:∀j:Fin 23,a≠alignToDword (byteAt buf j.val)):
  FrameOutside alignToDword buf 0 (params r k.val).len a:=by
  intro i _ hi
  have size:=(CopyDigit.sizes r k).2.1
  exact outside ⟨i,by omega⟩
theorem protected_run (s : MachineState) (p:s.pc=0x1ce8#64) (ss:s.getReg .x2=sp) (ro:rodata s) (r : Bool) (k : Fin 4)
    (layer:s.getReg .x13=BitVec.ofNat 64 (LayerContract.index r k)) (rank : Nat)
    (value:RankArithmetic.value (s.getReg .x11) (s.getReg .x12)=rank) (small:rank<(params r k.val).words) :
    let z:=params r k.val
    ∃n c t,n≤73+909*z.len ∧ c≤82+939*z.len ∧ Steps signImage s n c t ∧ t.pc=0x1d00#64 ∧
      (∀i,i<z.len→t.getByte (byteAt buf i)=BitVec.ofNat 8 (Logical.digits z rank i)) ∧
      (t.getMem (sp+8#64)=s.getReg .x1) ∧ (∀x,untouched x→t.getMem x=s.getMem x) ∧
      t.getReg .x2=sp ∧ (∀i:Fin 13,t.getReg (savedReg i)=(b1ce8 s).getReg (savedReg i)) := by
  dsimp only
  let u:=b1ce8 s
  obtain ⟨step,enter,link,arg,bptr,stored,keep⟩:=caller s p ss r k layer
  have table:rodata u:=by
    intro x hx all;apply (keep x ?_).trans (ro x hx all)
    intro eq;rw [sign_dataBase,eq] at hx;exact absurd hx (by decide)
  have st:u.getReg .x2=scratch+128:=ss
  have ranked:SignSearchBranch.rank u=rank:=by
    change (s.getReg .x12).toNat*2^64+(s.getReg .x11).toNat=_
    simpa only [RankArithmetic.value,Nat.mul_comm,Nat.add_comm] using value
  obtain ⟨n,c,t,sn,sc,body,back,bytes,mem,r2,_,_,saved⟩:=SignUnrankABI.run u enter (rodata_loaded u table) r k scratch buf rank
    ranked small arg bptr st (finiteBuffer r k) (by decide) (by rw [link];decide)
  have special:=avoids (sp+8#64) (by decide)
  refine ⟨6+n,6+c,t,by omega,by omega,step.trans body,back.trans link,bytes,
    (mem _ special.1 (outside_of r k _ special.2)).trans stored,?_,r2.trans ss,saved⟩
  intro a ha
  have distant:=avoids a ha.2
  exact (mem a distant.1 (outside_of r k a distant.2)).trans (keep a ha.1)
#print axioms protected_run
end ShrincsGolfCandidate.Caps2833.Signer.UnrankCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.UnrankCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical WotsRank.Machine
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev outside(r:Bool)(k:Fin 4)(x:Word):Prop:=untouched x ∧ ¬CopyDigit.range (CopyDigit.countBase r k) (params r k.val).len x

theorem untouched_low (x:Word)(low:x.toNat<0x40000):untouched x:=by
  refine ⟨?_,Or.inl (by omega),Or.inl (by omega)⟩
  intro eq;rw [eq] at low;exact absurd low (by decide)
theorem untouched_high (x:Word)(hi:0xe00000≤x.toNat):untouched x:=by
  refine ⟨?_,Or.inr (by omega),Or.inr (by omega)⟩
  intro eq;rw [eq] at hi;exact absurd hi (by decide)

structure Result (s t:MachineState)(r:Bool)(k:Fin 4)(rank:Nat)(paths:List (List Nat)):Prop where
 pc:t.pc=0x1d88#64
 values:CopyDigit.selectedAt t (CopyDigit.countBase r k) (selectedNodes (params r k.val) paths rank)
 saved:t.getMem (sp+8#64)=s.getReg .x1
 regs:∀i:Fin 13,t.getReg (savedReg i)=(b1ce8 s).getReg (savedReg i)
 stack:t.getReg .x2=sp
 mem(x:Word)(off:outside r k x):t.getMem x=s.getMem x

theorem all(s:MachineState)(pc:s.pc=0x1ce8#64)(r:Bool)(k:Fin 4)(rank:Nat)(paths:List (List Nat))
    (ro:rodata s)(sort:s.getReg .x13=BitVec.ofNat 64 (LayerContract.index r k))
    (val:RankArithmetic.value (s.getReg .x11) (s.getReg .x12)=rank)(small:rank<(params r k.val).words)
    (held:CopyDigit.Captured s (params r k.val) paths)(pr:CopyDigit.Setup s r k)(stride:s.getReg .x26=24#64):
    ∃n c t,n≤22000 ∧ c≤23000 ∧ Steps signImage s n c t ∧ Result s t r k rank paths:=by
  obtain ⟨n,c,u,nm,cm,steps,here,ds,stop,mu,spu,regs⟩:=protected_run s pc pr.stack ro r k sort rank val small
  have setup:CopyDigit.Setup u r k:=⟨spu,(mu _ (by decide)).trans pr.route,(regs 6).trans pr.layer⟩
  have rom:rodata u:=by
    intro x h b;rw [sign_dataBase] at h;exact (mu x (untouched_high x (by omega))).trans (ro x (by rwa [sign_dataBase]) b)
  obtain ⟨init,pos,cu,mi⟩:=CopyDigit.begin u here r k setup rom ((regs 11).trans stride)
  let v:=CopyDigit.initialized u
  have cap:CopyDigit.Captured v (params r k.val) paths:=by
    apply SignLeaf.Private.captured_keep r k _ held
    intro ch d j
    have low:=SignLeaf.Private.region_low (ch:=ch) (n:=70) le_rfl (x:=SignLeaf.Chain.location ch d j)
        ⟨d.val,d.isLt,j,by rw [Nat.zero_add]⟩
    exact (mi _).trans (mu _ (untouched_low _ low.2))
  have bytes(i:Nat)(live:i<(params r k.val).len):v.getByte (CopyDigit.digits i)=BitVec.ofNat 8 (Logical.digits (params r k.val) rank i):=by
    have addr:CopyDigit.digits i=byteAt buf i:=by unfold CopyDigit.digits byteAt buf;rw [BitVec.ofNat_add]
    rw [addr]
    have same:v.getByte (byteAt buf i)=u.getByte (byteAt buf i):=by unfold MachineState.getByte;rw [mi]
    exact same.trans (ds i live)
  obtain ⟨copy,back,sel,mc⟩:=CopyDigit.selected_copy v r k rank paths pos cu cap bytes
  let z:=params r k.val
  let t:=CopyDigit.iter v z.len
  have sz:=CopyDigit.sizes r k
  have rg(i:Fin 13):t.getReg (savedReg i)=(b1ce8 s).getReg (savedReg i):=by
    have free: savedReg i∉CopyDigit.temps:=by fin_cases i <;>decide
    exact ((CopyDigit.iter_regs v z.len) _ free).trans (((CopyDigit.start_regs u) _ free).trans (regs i))
  refine ⟨n+17+17*z.len,c+17+23*z.len,t,by dsimp only[z] at *;omega,by dsimp only[z] at *;omega,(steps.trans init).trans copy,back,sel,?_,rg,?_,?_⟩
  · have f:=CopyDigit.high_out _ _ sz.2.2 (sp+8#64) (by decide)
    exact (mc _ f).trans ((mi _).trans stop)
  · exact ((CopyDigit.iter_regs v z.len) .x2 (by decide)).trans (((CopyDigit.start_regs u) .x2 (by decide)).trans spu)
  · intro x ext;exact (mc x ext.2).trans ((mi x).trans (mu x ext.1))
#print axioms all
end ShrincsGolfCandidate.Caps2833.Signer.UnrankCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev liveRegs:List Reg:=[.x8,.x19,.x20,.x21,.x22,.x24,.x25,.x26]
abbrev quiet (r:Bool)(k:Fin 4)(x:Word) := elsewhere k x ∧ outside x ∧ UnrankCall.outside r k x
structure Hit(s t:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(os:List Nat)(o:Opening):Prop where
 pc:t.pc=0x1d88#64
 stack:t.getReg .x2=sp
 ctr:t.getReg .x27=W o.counter
 block:t.getReg .x9=W (params (route p) k.val).block
 tweak:t.getReg .x18=W (36+256*k.val)
 addr:t.getReg .x23=W (Heap.firstSlot (route p) k)
 stop:t.getMem (sp+8#64)=W (fuel (route p) k)
 kept(q:Reg)(live:q∈liveRegs):t.getReg q=s.getReg q
 frame(x:Word)(free:quiet (route p) k x):t.getMem x=s.getMem x
 low:t.getMem (store k)=W o.quotient
 high:t.getMem (store k+8#64)=W (o.quotient/2^64)
 val:CopyDigit.selectedAt t (CopyDigit.countBase (route p) k) o.chains
 quotient:o.quotient=a/(params (route p) k.val).divisor
 next:o.outer=os
 inside:o.counter<fuel (route p) k
 chainSize:o.chains.length=(params (route p) k.val).len
 chainRange:∀v∈o.chains,v<ChainSize

theorem quota_safe(r:Bool)(k:Fin 4)(i:Fin 2):
   UnrankCall.outside r k (store k+W (8*i.val)):=by
  let a:=store k+W (8*i.val)
  have region:0x11ba0≤a.toNat ∧ a.toNat<0x11be0:=by fin_cases i <;>fin_cases k <;>decide
  refine ⟨UnrankCall.untouched_low a (by omega),?_⟩
  rintro ⟨j,hj,b,eq⟩
  have sm:=(CopyDigit.sizes r k).2.2
  have eb:=congrArg BitVec.toNat eq
  have bz:=b.isLt
  rw [CopyDigit.outVal _ _ (by omega)] at eb
  change a.toNat=_ at eb
  omega

theorem hit_run(s u:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(os:List Nat)(paths:List (List Nat))(child:Dig)(o:Opening)
  (h:Search s u p k a os paths (some o))(args:Input s p k child)(saved:CopyDigit.Captured s (params (route p) k.val) paths)
  (rb:s.getMem sp=if route p then 16#64 else 0#64):
  ∃n c t,n≤22000 ∧ c≤23000 ∧ Steps signImage u n c t ∧ Hit s t p k a os o:=by
  let r:=route p
  let rank:=RankArithmetic.value (u.getReg .x11) (u.getReg .x12)
  have hs:u.getReg .x2=sp:=(h.regs .x2 (by decide)).trans args.ptr.stack
  have hr:rodata u:=by
    intro x lo hi;have above:0xe00000≤x.toNat:=by rw [sign_dataBase] at lo;omega
    exact (h.mem x (different k _ (by omega)) (Or.inr (by change 0xdfff98≤x.toNat;omega))).trans (args.rom _ lo hi)
  have cap:CopyDigit.Captured u (params r k.val) paths:=by
    apply SignLeaf.Private.captured_keep r k _ saved
    intro ch d i
    have zone:=SignLeaf.Private.region_low (ch:=ch) (n:=70) le_rfl (x:=SignLeaf.Chain.location ch d i) ⟨d.val,d.isLt,i,by rw [Nat.zero_add]⟩
    exact h.mem _ (different k _ (by omega)) (Or.inl (by change _<0xdfff38;omega))
  have setup:CopyDigit.Setup u r k:=⟨hs,(h.mem sp (different k _ (by decide)) (Or.inl (by decide))).trans rb,
    (h.regs .x21 (by decide)).trans args.ptr.k⟩
  obtain ⟨pc,ctr,q,vals,next⟩:=h.finish
  obtain ⟨n,c,t,sn,sc,body,w⟩:=UnrankCall.all u pc r k rank paths hr h.index rfl h.rank cap setup ((h.regs .x26 (by decide)).trans args.ptr.stride)
  have kept(reg:Reg)(m:reg∈liveRegs):t.getReg reg=s.getReg reg:=by
    have keepu:u.getReg reg=s.getReg reg:=h.regs _ (by cases reg <;>simp_all [liveRegs,changes,LimbDivision.replaced,clob,Digest.stepTemps])
    apply Eq.trans _ keepu
    have ex:∃j:Fin 13,WotsRank.Machine.savedReg j=reg:=by
      simp only [liveRegs,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exact ⟨1,rfl⟩;exact ⟨4,rfl⟩;exact ⟨5,rfl⟩;exact ⟨6,rfl⟩
      exact ⟨7,rfl⟩;exact ⟨9,rfl⟩;exact ⟨10,rfl⟩;exact ⟨11,rfl⟩
    obtain ⟨j,eq⟩:=ex
    have rv:t.getReg reg=(b1ce8 u).getReg reg:=eq ▸ w.regs j
    apply rv.trans
    cases reg <;>simp [liveRegs] at m <;>rfl
  have safe0:UnrankCall.outside r k (store k):=by simpa using quota_safe r k 0
  have safe1:UnrankCall.outside r k (store k+8#64):=quota_safe r k 1
  refine ⟨n,c,t,sn,sc,body,w.pc,w.stack,(w.regs 12).trans ctr,(w.regs 2).trans h.unit,(w.regs 3).trans h.tweak,
     (w.regs 8).trans h.loAddr,w.saved.trans h.maxSlot,kept,fun x av=>(w.mem x av.2.2).trans (h.mem x av.1 av.2.1),
     ?_,?_,?_,q,next,h.inside,?_,?_⟩
  · rw [q];exact (w.mem _ safe0).trans h.low
  · rw [q];exact (w.mem _ safe1).trans h.high
  · rw [vals];exact w.values
  · rw [vals];simp [selectedNodes]
  · rw [vals];exact CopyDigit.selected_canonical saved _
#print axioms hit_run
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
def stop(s t:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(os:List Nat) : Option Opening→Prop
| none => t.pc=0x1e08#64 ∧ t.getReg .x2=sp ∧ ∀x,elsewhere k x → outside x→t.getMem x=s.getMem x
| some o => Hit s t p k a os o
theorem run(s:MachineState)(p:Logical.Position)(k:Fin 4)(a:Nat)(os:List Nat)(paths:List (List Nat))(child:Dig)
    (small:a<2^128)(args:Input s p k child)(record:Heap.material s (Heap.firstSlot (route p) k) (a::os))
    (saved:CopyDigit.Captured s (params (route p) k.val) paths)(rb:s.getMem sp=if route p then 16#64 else 0#64):
    SimRun signImage s (grindProgram p k child a os paths ((params (route p) k.val).block*183) 0)
      (77+42*fuel (route p) k+22000) (fun u o c=>stop s u p k a os o ∧ c.cycles≤cycles (route p) k+23000) :=by
  apply (physical s p k a os paths child small args record).then_steps_var
  rintro t o c ⟨hit,cy⟩ _
  cases o with
  | none=>
    have stk:t.getReg .x2=sp:=(hit.regs _ (by decide)).trans args.ptr.stack
    obtain ⟨steps,atExit,ss,fr⟩:=exhausted t hit.finish.1 stk (hit.count.trans hit.maxSlot.symm)
    exact ⟨6,6,_,by decide,steps,⟨atExit,ss,fun x d w=>(fr _).trans (hit.mem x d w)⟩,
      by change c.cycles+6≤_;omega⟩
  | some o=>
    obtain ⟨n,fee,u,nm,fm,steps,out⟩:=hit_run s t p k a os paths child o hit args saved rb
    exact ⟨_,_,u,nm,steps,out,by change c.cycles+fee≤_;omega⟩
#print axioms run
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end
