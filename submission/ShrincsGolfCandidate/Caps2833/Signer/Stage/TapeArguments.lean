import ShrincsGolfCandidate.Caps2833.Signer.Stage.LowerQuery
import ShrincsGolfCandidate.Caps2833.Signer.Stage.TopFirstLoop
import ShrincsGolfCandidate.Caps2833.Signer.Stage.EntryState
import ShrincsGolfCandidate.Caps2833.PacketKeygenCall
import ShrincsGolfCandidate.Caps2833.KG.Partition
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Signer.Stage.Resident
import ShrincsGolfCandidate.Caps2833.Signer.HtControlBlocksA
import ShrincsGolfCandidate.Caps2833.Forest.SignerTopData

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 550000
def tapeLoc(i:Nat)(j:Fin 4):Word:=inputPtr+BitVec.ofNat 64 (32*i+8*j.val)
theorem tape_addr(i:Nat)(k:Fin 4):
  BitVec.ofNat 64 (0x160000+32*i)+BitVec.ofNat 64 (8*k.val)=tapeLoc i k:=by
  change BitVec.ofNat 64 (0x160000+32*i)+BitVec.ofNat 64 (8*k.val)=BitVec.ofNat 64 0x160000+BitVec.ofNat 64 (32*i+8*k.val)
  rw [←BitVec.ofNat_add,←BitVec.ofNat_add,Nat.add_assoc]

theorem Lower.tape_words (s:MachineState)(xs:List Dig)(base:Nat)(stored:Lower.stored s base xs):
  ∀i,i<xs.length→∀j:Fin 4,s.getMem (tapeLoc (base+i) j)=(xs[i]?.getD 0).extractLsb' (64*j.val) 64:=by
  induction xs generalizing base with
  | nil=>simp
  | cons a xs ih=>
    intro i hi j
    cases i with
    | zero=>simp only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some];rw [←tape_addr];exact stored.1 j
    | succ i=>rw [show base+(i+1)=base+1+i by omega,List.getElem?_cons_succ];exact ih (base+1) stored.2 i (by simp at hi;omega) j

theorem TopFirst.tape_words (s:MachineState)(xs:List Dig)(base:Nat)(stored:TopFirst.stored s base xs):
  ∀i,i<xs.length→∀j:Fin 4,s.getMem (tapeLoc (base+i) j)=(xs[i]?.getD 0).extractLsb' (64*j.val) 64:=by
  induction xs generalizing base with
  | nil=>simp
  | cons a xs ih=>
    intro i hi j
    cases i with
    | zero=>simp only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some];rw [←tape_addr];exact stored.1 j
    | succ i=>rw [show base+(i+1)=base+1+i by omega,List.getElem?_cons_succ];exact ih (base+1) stored.2 i (by simp at hi;omega) j

theorem TopTail44.tape_words (s:MachineState)(xs:List Dig)(base:Nat)(stored:TopTail44.stored s base xs):
  ∀i,i<xs.length→∀j:Fin 4,s.getMem (tapeLoc (base+i) j)=(xs[i]?.getD 0).extractLsb' (64*j.val) 64:=by
  induction xs generalizing base with
  | nil=>simp
  | cons a xs ih=>
    intro i hi j
    cases i with
    | zero=>simp only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some];rw [←tape_addr];exact stored.1 j
    | succ i=>rw [show base+(i+1)=base+1+i by omega,List.getElem?_cons_succ];exact ih (base+1) stored.2 i (by simp at hi;omega) j

theorem TopDeep.tape_words (s:MachineState)(xs:List Dig)(base:Nat)(stored:TopDeep.stored s base xs):
  ∀i,i<xs.length→∀j:Fin 4,s.getMem (tapeLoc (base+i) j)=(xs[i]?.getD 0).extractLsb' (64*j.val) 64:=by
  induction xs generalizing base with
  | nil=>simp
  | cons a xs ih=>
    intro i hi j
    cases i with
    | zero=>simp only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some];rw [←tape_addr];exact stored.1 j
    | succ i=>rw [show base+(i+1)=base+1+i by omega,List.getElem?_cons_succ];exact ih (base+1) stored.2 i (by simp at hi;omega) j

theorem TopTail296.tape_words (s:MachineState)(xs:List Dig)(base:Nat)(stored:TopTail296.stored s base xs):
  ∀i,i<xs.length→∀j:Fin 4,s.getMem (tapeLoc (base+i) j)=(xs[i]?.getD 0).extractLsb' (64*j.val) 64:=by
  induction xs generalizing base with
  | nil=>simp
  | cons a xs ih=>
    intro i hi j
    cases i with
    | zero=>simp only [Nat.add_zero,List.getElem?_cons_zero,Option.getD_some];rw [←tape_addr];exact stored.1 j
    | succ i=>rw [show base+(i+1)=base+1+i by omega,List.getElem?_cons_succ];exact ih (base+1) stored.2 i (by simp at hi;omega) j
theorem packet_args(s:MachineState)(r:Bool)(k:Fin 4)(i:Nat)(used:i<Groups.count r k)(xs:List Dig)
 (ptr:s.getReg .x10=inputPtr)(size:s.getReg .x11=.ofNat 64 (Groups.desc k i).size)(dest:s.getReg .x12=Groups.dest k i)
 (sptr:s.getReg .x2=sp)(ro:rodata s)(length:xs.length=physicalCount (Groups.desc k i).size)
 (stored:∀j,j<xs.length→∀b:Fin 4,s.getMem (tapeLoc j b)=(xs[j]?.getD 0).extractLsb' (64*b.val) 64):
 Arguments s (Groups.desc k i).size inputPtr (Groups.dest k i) 0xdff930#64 (signTables (Groups.desc k i).size) 0xffc668#64 (fun j=>xs[j]?.getD 0):=by
  obtain ⟨supported,gBound,_⟩:=Groups.geom used
  let c:=Groups.desc k i
  have v:(Groups.dest k i).toNat=0x220000+24*c.firstLabel:=by
    change (0x220000+24*c.firstLabel)%2^64=_
    apply Nat.mod_eq_of_lt;change c.firstLabel+c.size≤23552 at gBound;omega
  have buf:physicalCount c.size≤258:=by rcases supported with h|h|h <;>change c.size=_ at h <;>rw [h] <;>decide
  have limits(g:Nat)(valid:g=512 ∨ g=44 ∨ g=296):
      (signTables g).toNat%4=0 ∧ Region (signTables g).toNat (4*PacketAlgorithm.boundWidth g) ∧
      0xdff930+1120≤(signTables g).toNat:=by
    rcases valid with rfl|rfl|rfl <;>exact ⟨by decide,⟨by decide⟩,by decide⟩
  obtain ⟨ta,ts,th⟩:=limits c.size supported
  refine ⟨ptr,size,dest,sptr,supported,by decide,by decide,?_,ta,?_,?_,by constructor;decide,ts,?_,?_,?_,⟨th,by decide⟩,?_,Static.limits ro _ supported,Static.magicData ro⟩
  · rw [v];omega
  · constructor;change 0x160000+32*physicalCount c.size≤0x1000000;omega
  · constructor;rw [v];change c.firstLabel+c.size≤23552 at gBound;change _+24*c.size≤0x1000000;omega
  · change 0x160000+32*physicalCount c.size+8≤0xdff930;omega
  · rw [v];change c.firstLabel+c.size≤23552 at gBound;change _+24*c.size+8≤0xdff930;omega
  · rw [v];change 0x160000+32*physicalCount c.size+8≤_;omega
  · intro j h b;exact stored j (length.symm ▸ h) b
#print axioms packet_args
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 550000
def coreMem(x:Word):Prop:=safe x ∨ x=sp+16 ∨ (sp.toNat+120≤x.toNat ∧ x.toNat<sp.toNat+224)
theorem core_rom {base s:MachineState}{p:Position}{k:Fin 4}{sk:SecretKey}
    (initial:Input base sk p k)(st:Core base s p k):rodata s:=by
  intro x lo hi
  have high:0xe00000≤x.toNat:=by rw [sign_dataBase] at lo;omega
  exact (st.frame x ⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩).trans (initial.rom x lo hi)
theorem decoder_frame (r:Bool)(k:Fin 4)(i:Nat)(active:i<Groups.count r k)(x:Word)(live:coreMem x):
  away x (Groups.dest k i).toNat (24*(Groups.desc k i).size) ∧ away x 0xdff930 1120:=by
  have room:=(Groups.geom active).2.1
  have addr:(Groups.dest k i).toNat=0x220000+24*(Groups.desc k i).firstLabel:=by
    unfold Groups.dest;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [addr];unfold away
  rcases live with ⟨_,pool,stack⟩|rfl|⟨low,high⟩
  · exact ⟨by rcases pool with low|high <;>omega,by rcases stack with low|high <;>omega⟩
  · exact ⟨Or.inr (by change _≤0xdffda0;omega),Or.inr (by decide)⟩
  · change 0xdffd90+120≤_ at low
    exact ⟨Or.inr (by omega),Or.inr (by omega)⟩

structure Decoded (base s t:MachineState)(p:Position)(k:Fin 4)(i:Nat)(prior fresh:List Dig)(ret:Word):Prop where
 pc:t.pc=ret
 core:Core base t p k
 full:Groups.Full t (route p) k (prior++fresh) (i+1)
 regs:RegsPreserved callerSaved s t
 mem:∀x,coreMem x→t.getMem x=s.getMem x

theorem decoded {base s:MachineState}{sk:SecretKey}{p:Position}{k:Fin 4} (i:Nat)(used:i<Groups.count (route p) k)(prior fresh:List Dig)
 (initial:Input base sk p k)(st:Core base s p k)(full:Groups.Full s (route p) k prior i)(len:prior.length=(Groups.desc k i).firstQuery)
 (sz:fresh.length=physicalCount (Groups.desc k i).size)(vals:∀ j,j<fresh.length→∀b:Fin 4,s.getMem (tapeLoc j b)=(fresh[j]?.getD 0).extractLsb' (64*b.val) 64)
 (pc:s.pc=0x3d50#64)(raw:s.getReg .x10=inputPtr)(group:s.getReg .x11=.ofNat 64 (Groups.desc k i).size)
 (output:s.getReg .x12=Groups.dest k i)(ret:Word)(ra:s.getReg .x1=ret)(even:ret &&& 0xfffffffffffffffe#64=ret):
 ∃n c t,Steps signImage s n c t ∧ n≤3500000 ∧ c≤5000000 ∧ Decoded base s t p k i prior fresh ret:=by
  let a:=packet_args s (route p) k i used fresh raw group output st.registers.1 (core_rom initial st) sz vals
  obtain ⟨n,c,t,steps,ns,cs,result⟩:=PacketSignCall.physical s _ _ _ _ _ pc a
  have frame(x:Word)(hx:coreMem x):t.getMem x=s.getMem x:=by
    have d:=decoder_frame (route p) k i used x hx
    exact result.unchanged x d.1 d.2
  refine ⟨n,c,t,steps,ns,cs,by rw [result.pc,ra,even],st.move ?_ frame,Groups.append_group prior fresh i used len full result,result.regs,frame⟩
  intro q h;apply result.regs
  cases q <;>simp [preserved,callerSaved] at *
#print axioms decoded
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
def poolMem(x:Word):Prop:=0x220000≤x.toNat ∧ x.toNat<0x2b0000
abbrev retained(x:Word):Prop:=coreMem x ∨ poolMem x
theorem no_store(x:Word)(hx:retained x):
 (x.toNat<0xdffdA8 ∨ 0xdffe08≤x.toNat) ∧ (x.toNat<0x160000 ∨ 0x162040≤x.toNat):=by
 rcases hx with (⟨ta,_,st⟩|rfl|⟨low,high⟩)|⟨low,high⟩
 · exact ⟨by rcases st with l|u <;>omega,ta⟩
 · decide
 · change 0xdffd90+120≤_ at low
   exact ⟨Or.inr (by omega),Or.inr (by omega)⟩
 · exact ⟨Or.inl (by omega),Or.inr (by omega)⟩

theorem hash_frame (s t:MachineState)(n:Nat)(small:n≤258)(keep:Lower.keep s t 0 n):
 ∀x,retained x→t.getMem x=s.getMem x:=by
 intro x hx
 have off:=no_store x hx
 apply keep
 · rintro rfl;rcases off.1 with h|h <;>contradiction
 · intro j eq;rw [eq] at off;fin_cases j <;>rcases off.1 with h|h <;>contradiction
 · rintro ⟨i,hi,j,eq⟩
   have ali:=off.2;rw [eq] at ali
   have idx:=j.isLt
   simp only [Lower.location,Lower.slot,Nat.zero_add,BitVec.toNat_add,BitVec.toNat_ofNat] at ali
   omega

theorem keys {base s:MachineState}{p:Position}{k:Fin 4}{sk:SecretKey}
 (initial:Input base sk p k)(st:Core base s p k):s.getMem 0#64=sk.extractLsb' 0 64 ∧ s.getMem 8#64=sk.extractLsb' 64 64:=by
 have src:=initial.secret
 change readBuffer base (0#64).toNat (8*4)=_ at src
 rw [readBuffer_eq_packWords base 0#64 4 (by decide) (by decide)] at src
 let words(j:Fin 4):=base.getMem (0#64+BitVec.ofNat 64 (8*j.val))
 have cell(j:Fin 4):words j=sk.extractLsb' (64*j.val) 64:=by
   rw [←src]
   exact (ShrincsGolfCandidate.F5_2871.Requests.unpackWord_packWords words j).symm
 exact ⟨(st.frame _ (by unfold safe;decide)).trans (cell 0),(st.frame _ (by unfold safe;decide)).trans (cell 1)⟩
theorem from_header (s t:MachineState) (f:∀x:Word,(x.toNat<0xdffdc8 ∨ 0xdffe08≤x.toNat)→t.getMem x=s.getMem x):
 ∀x:Word,retained x→t.getMem x=s.getMem x:=by
 intro x hx;have zone:=(no_store x hx).1;exact f x (by omega)
#print axioms hash_frame
#print axioms keys
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
abbrev clobbers(extra:Bool):List Reg:=if extra then .x9::.x1::callerSaved else .x1::callerSaved
structure GroupDone(base s t:MachineState)(p:Position)(k:Fin 4)(i:Nat)(prior fresh:List Dig)(ret:Word)(special:Bool)(fee:ExecCost):Prop where
 pc:t.pc=ret
 core:Core base t p k
 full:Groups.Full t (route p) k (prior++fresh) (i+1)
 regs:RegsPreserved (clobbers special) s t
 mem:∀x,coreMem x→t.getMem x=s.getMem x
 fixed:special=true→t.getReg .x9=0x22f000#64
 len:fresh.length=physicalCount (Groups.desc k i).size
 cycles:fee.cycles≤5100000
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
abbrev groupSteps:=3505002
abbrev groupFee:=5100002
theorem repeat_groups (askAt:Nat→OracleComp HashSpec Dig)(phase:MachineState→List Dig→Nat→Prop)(start width max:Nat)
   (one:∀(s:MachineState)(prior:List Dig)(j:Nat),j<max→phase s prior j→prior.length=start+width*j→
      SimRun signImage s (batch askAt width (start+width*j)) groupSteps
        (fun t xs fee=>phase t (prior++xs) (j+1) ∧ xs.length=width ∧ fee.cycles≤groupFee))
   (s:MachineState)(prior:List Dig)(beginning:phase s prior 0)(len:prior.length=start)(n:Nat)(limit:n≤max):
   SimRun signImage s (batch askAt (width*n) start) (groupSteps*n)
     (fun t xs fee=>phase t (prior++xs) n ∧ xs.length=width*n ∧ fee.cycles≤groupFee*n):=by
 induction n with
 | zero=>
   change SimRun signImage s (pure ([]:List Dig)) 0 _
   apply (SimRun.of_steps_val ([]:List Dig) (Steps.refl (image:=signImage) s)).conseq le_rfl
   rintro t xs fee ⟨rfl,rfl,rfl⟩ _;exact ⟨by simpa using beginning,rfl,by decide⟩
 | succ n ih=>
   rw [Nat.mul_succ width,KG.Partition.batch_append]
   have both:=(ih (by omega)).bind (m₂:=groupSteps)
     (ideal₂:=fun xs=>do
        let ys←batch askAt width (start+width*n)
        pure (xs++ys))
     (P₂:=fun _ xs a t out b=>phase t (prior++out) (n+1) ∧ out.length=width*n+width ∧ a.cycles+b.cycles≤groupFee*(n+1))
     (fun t xs a h _=>by
       obtain ⟨st,sz,fee⟩:=h
       have run:=one t (prior++xs) n (by omega) st (by rw [List.length_append,len,sz])
       have mapped:=run.map (xs++·)
       rw [map_eq_bind_pure_comp] at mapped
       apply mapped.conseq le_rfl
       rintro u out b ⟨ys,⟨endp,widthEq,time⟩,rfl⟩ _
       exact ⟨by simpa only [List.append_assoc] using endp,by rw [List.length_append,sz,widthEq],by rw [Nat.mul_succ];omega⟩)
   apply both.conseq (by rw [Nat.mul_succ])
   rintro t xs fee ⟨q,old,a,b,h,_,done,_,rfl⟩ _;exact done
#print axioms repeat_groups
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end
end

section
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical OracleComp OracleSpec PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 450000
def rate(P:MachineState→List Dig→Prop)(n c:Nat)(s:MachineState)(xs:List Dig)(fee:ExecCost):Prop:=
 P s xs ∧ xs.length=n ∧ fee.cycles≤c
theorem join {s:MachineState} (f:Nat→OracleComp HashSpec Dig)(m n k1 k2 c1 c2:Nat)
 (P Q:MachineState→List Dig→Prop)
 (front:SimRun signImage s (batch f m 0) k1 (rate P m c1))
 (last:∀t zs,P t zs→zs.length=m→SimRun signImage t (batch f n m) k2 (rate (fun u xs=>Q u (zs++xs)) n c2)):
 SimRun signImage s (batch f (m+n) 0) (k1+k2) (rate Q (m+n) (c1+c2)):=by
 rw [KG.Partition.batch_append,Nat.zero_add]
 have both:=front.bind (ideal₂:=fun old=>do let xs←batch f n m;pure (old++xs)) (m₂:=k2)
   (P₂:=fun t old a u out b=>Q u out ∧ out.length=m+n ∧ a.cycles+b.cycles≤c1+c2)
   (fun t old a h _=>by
     obtain ⟨mid,len,fee⟩:=h
     have after:=(last t old mid len).map (old++·)
     rw [map_eq_bind_pure_comp] at after
     apply after.conseq le_rfl
     rintro u out b ⟨xs,⟨complete,sz,tm⟩,rfl⟩ _
     exact ⟨complete,by rw [List.length_append,len,sz],by omega⟩)
 apply both.conseq le_rfl
 rintro u xs z ⟨_,_,a,b,_,_,hp,_,rfl⟩ _;exact hp
#print axioms join
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
abbrev W(n:Nat):Word:=.ofNat 64 n
abbrev keepReg(s t:MachineState)(q:Reg):=t.getReg q=s.getReg q
structure First(s:MachineState)(j:Nat):Prop where
 pc:s.pc=if j=5 then 0x12a8#64 else 0x1208#64
 index:s.getReg .x21=W j
 factor:s.getReg .x22=0x102000#64
 stop:s.getReg .x24=TopFirst.slot 258
 bump:s.getReg .x23=4096#64
 stride:s.getReg .x25=24#64
 pool:s.getReg .x9=0x220000#64
 limit:s.getReg .x18=5#64
structure Deep(s:MachineState)(j:Nat):Prop where
 pc:s.pc=if j=7 then 0x140c#64 else 0x136c#64
 index:s.getReg .x21=W j
 factor:s.getReg .x22=0x102000#64
 tag:s.getReg .x23=0x52232d#64
 stop:s.getReg .x25=TopDeep.slot 258
 bump:s.getReg .x24=4096#64
 stride:s.getReg .x18=24#64
 pool:s.getReg .x27=0x22f420#64
 limit:s.getReg .x9=7#64
structure Low(s:MachineState)(r:Bool)(k:Fin 4)(j:Nat):Prop where
 pc:s.pc=if j=Groups.count r k then 0x15c8#64 else 0x1520#64
 index:s.getReg .x23=W j
 tag:s.getReg .x25=W (45+256*k.val)
 stop:s.getReg .x9=Lower.slot 258
 bump:s.getReg .x27=4096#64
 pool:s.getReg .x18=0x220000#64
 limit:s.getReg .x21=W (Groups.count r k)
 depth:s.getReg .x22=W (height r k.val)
 leaves:s.getReg .x24=W (leafCount r k.val)

theorem Core.stable {b s t:MachineState}{p:Position}{k:Fin 4}(core:Core b s p k){except:List Reg}
 (regs:RegsPreserved except s t)(sep:∀q∈preserved,q∉except)(mem:∀x,t.getMem x=s.getMem x):Core b t p k:=
 core.move (fun q h=>regs q (sep q h)) (fun x _=>mem x)
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
private theorem deep_next(j:Fin 7):
 ((W j.val+1#64)!=7#64)=decide (j.val+1≠7):=by decide +revert +kernel
theorem Deep.bump_run (s t:MachineState)(j:Fin 7)(old:Deep s j.val)(pc:t.pc=0x1404#64)
    (regs:RegsPreserved (clobbers false) s t):
    let u:=b1404 t
    Steps signImage t 2 2 u ∧ Deep u (j.val+1) ∧ RegsPreserved [.x21] t u ∧ ∀x,u.getMem x=t.getMem x:=by
  let u:=b1404 t
  have ir:t.getReg .x21=W j.val:=(regs _ (by decide)).trans old.index
  have lr:t.getReg .x9=7#64:=(regs _ (by decide)).trans old.limit
  have cmp:u.pc=(if j.val+1=7 then 0x140c#64 else 0x136c#64):=by
    change (if (t.getReg .x21+1#64)!=(t.getReg .x9) then _ else _)=_
    rw [ir,lr,deep_next  j]
    by_cases h:j.val+1=7 <;>simp [h,E.eval]
  have next:u.getReg .x21=W (j.val+1):=by change t.getReg .x21+1#64=_;rw [ir];exact (BitVec.ofNat_add ..).symm
  have kept:RegsPreserved [.x21] t u:=SymState.regsPreserved (st:=b1404Sym.res.st) (by decide) t _
  exact ⟨b1404_steps t pc (by trivial),⟨cmp,next,(kept .x22 (by decide)).trans ((regs _ (by decide)).trans old.factor),(kept .x23 (by decide)).trans ((regs _ (by decide)).trans old.tag),(kept .x25 (by decide)).trans ((regs _ (by decide)).trans old.stop),(kept .x24 (by decide)).trans ((regs _ (by decide)).trans old.bump),(kept .x18 (by decide)).trans ((regs _ (by decide)).trans old.stride),(kept .x27 (by decide)).trans ((regs _ (by decide)).trans old.pool),(kept .x9 (by decide)).trans ((regs _ (by decide)).trans old.limit)⟩,kept,fun _=>rfl⟩
#print axioms Deep.bump_run
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
private theorem first_next(j:Fin 5):
 ((W j.val+1#64)!=5#64)=decide (j.val+1≠5):=by decide +revert +kernel
theorem First.bump_run (s t:MachineState)(j:Fin 5)(old:First s j.val)(pc:t.pc=0x12a0#64)
    (regs:RegsPreserved (clobbers false) s t):
    let u:=b12a0 t
    Steps signImage t 2 2 u ∧ First u (j.val+1) ∧ RegsPreserved [.x21] t u ∧ ∀x,u.getMem x=t.getMem x:=by
  let u:=b12a0 t
  have ir:t.getReg .x21=W j.val:=(regs _ (by decide)).trans old.index
  have lr:t.getReg .x18=5#64:=(regs _ (by decide)).trans old.limit
  have cmp:u.pc=(if j.val+1=5 then 0x12a8#64 else 0x1208#64):=by
    change (if (t.getReg .x21+1#64)!=(t.getReg .x18) then _ else _)=_
    rw [ir,lr,first_next  j]
    by_cases h:j.val+1=5 <;>simp [h,E.eval]
  have next:u.getReg .x21=W (j.val+1):=by change t.getReg .x21+1#64=_;rw [ir];exact (BitVec.ofNat_add ..).symm
  have kept:RegsPreserved [.x21] t u:=SymState.regsPreserved (st:=b12a0Sym.res.st) (by decide) t _
  exact ⟨b12a0_steps t pc (by trivial),⟨cmp,next,(kept .x22 (by decide)).trans ((regs _ (by decide)).trans old.factor),(kept .x24 (by decide)).trans ((regs _ (by decide)).trans old.stop),(kept .x23 (by decide)).trans ((regs _ (by decide)).trans old.bump),(kept .x25 (by decide)).trans ((regs _ (by decide)).trans old.stride),(kept .x9 (by decide)).trans ((regs _ (by decide)).trans old.pool),(kept .x18 (by decide)).trans ((regs _ (by decide)).trans old.limit)⟩,kept,fun _=>rfl⟩
#print axioms First.bump_run
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block PacketContract
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
private theorem low_next(r:Bool)(k:Fin 4)(j:Fin 46):
 ((W j.val+1#64)!=W (Groups.count r k))=decide (j.val+1≠Groups.count r k):=by decide +revert +kernel
theorem Low.bump_run (s t:MachineState)(r:Bool)(k:Fin 4)(j:Fin 46)(old:Low s r k j.val)(pc:t.pc=0x15c0#64)
    (regs:RegsPreserved (clobbers false) s t):
    let u:=b15c0 t
    Steps signImage t 2 2 u ∧ Low u r k (j.val+1) ∧ RegsPreserved [.x23] t u ∧ ∀x,u.getMem x=t.getMem x:=by
  let u:=b15c0 t
  have ir:t.getReg .x23=W j.val:=(regs _ (by decide)).trans old.index
  have lr:t.getReg .x21=W (Groups.count r k):=(regs _ (by decide)).trans old.limit
  have cmp:u.pc=(if j.val+1=Groups.count r k then 0x15c8#64 else 0x1520#64):=by
    change (if (t.getReg .x23+1#64)!=(t.getReg .x21) then _ else _)=_
    rw [ir,lr,low_next r k j]
    by_cases h:j.val+1=Groups.count r k <;>simp [h,E.eval]
  have next:u.getReg .x23=W (j.val+1):=by change t.getReg .x23+1#64=_;rw [ir];exact (BitVec.ofNat_add ..).symm
  have kept:RegsPreserved [.x23] t u:=SymState.regsPreserved (st:=b15c0Sym.res.st) (by decide) t _
  exact ⟨b15c0_steps t pc (by trivial),⟨cmp,next,(kept .x25 (by decide)).trans ((regs _ (by decide)).trans old.tag),(kept .x9 (by decide)).trans ((regs _ (by decide)).trans old.stop),(kept .x27 (by decide)).trans ((regs _ (by decide)).trans old.bump),(kept .x18 (by decide)).trans ((regs _ (by decide)).trans old.pool),(kept .x21 (by decide)).trans ((regs _ (by decide)).trans old.limit),(kept .x22 (by decide)).trans ((regs _ (by decide)).trans old.depth),(kept .x24 (by decide)).trans ((regs _ (by decide)).trans old.leaves)⟩,kept,fun _=>rfl⟩
#print axioms Low.bump_run
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section

namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000

private theorem fixed {base s u : MachineState}{p:Position}{k:Fin 4}{v:Word}
    (st:Core base s p k)(regs:∀q∈preserved,u.getReg q=s.getReg q)
    (mem:∀x:Word,u.getMem x=if x=sp+8 then v else s.getMem x):
    Core base u p k:=by
  apply st.move regs
  intro x hx
  rw [mem,if_neg]
  rintro rfl
  rcases hx with h|h|⟨h,_⟩
  · exact (by unfold safe;decide : ¬safe (sp+8)) h
  · exact (by decide : sp+8≠sp+16) h
  · exact (by decide : ¬sp.toNat+120≤(sp+8).toNat) h

private theorem finish {base s u : MachineState}{sk:SecretKey}{p:Position}{k:Fin 4}{tape:List Dig}
    (initial:Input base sk p k)(st:Core base u p k)(full:Groups.Full s (route p) k tape (Groups.count (route p) k))
    (pool:∀x:Word,0x220000≤x.toNat→x.toNat<0x2b0000→u.getMem x=s.getMem x)
    (count:u.getReg .x24=W (leafCount (route p) k.val))(depth:u.getReg .x22=W (height (route p) k.val))
    (bias:k.val≠3→u.getMem (sp+8)=W (2^height (route p) k.val)):
    ∀ bill:ExecCost,bill.cycles≤250000000→Output base (b15cc u) p k tape bill:=by
  let t:=b15cc u
  have reg:RegsPreserved [.x9,.x21,.x23,.x25,.x27] u t:=
    SymState.regsPreserved (st:=b15ccSym.res.st) (by decide) u _
  have mem(x:Word):t.getMem x=u.getMem x:=rfl
  have core:=st.stable reg (by intro q;cases q <;>decide) mem
  have fin:Groups.Full t (route p) k tape (Groups.count (route p) k):=
    Groups.keep le_rfl full (fun x lo hi=>(mem x).trans (pool x lo hi))
  intro bill cost
  refine ⟨rfl,?_,resident t _ _ _ _ (core_rom initial core) fin,core.rate,core.spills,core.frame,cost⟩
  obtain ⟨stack,layer,tree,root,leaf⟩:=core.registers
  exact ⟨stack,rfl,rfl,layer,rfl,tree,leaf,(reg _ (by decide)).trans count,
    rfl,rfl,(reg _ (by decide)).trans depth,root,fun h=>(mem _).trans (bias h),fun _=>core.rate⟩

private theorem pool_ne (x:Word)(upper:x.toNat<0x2b0000):x≠sp+8:=by
  rintro rfl
  exact (by decide : ¬(sp+8).toNat<0x2b0000) upper

theorem top_exit {base s:MachineState}{sk:SecretKey}{p:Position}{tape:List Dig}
    (initial:Input base sk p 3)(st:Core base s p 3)(full:Groups.Full s (route p) 3 tape (Groups.count (route p) 3))
    (pc:s.pc=0x14ac#64):∃ t,Steps signImage s 11 11 t ∧
       ∀bill:ExecCost,bill.cycles≤250000000→Output base t p 3 tape bill:=by
  let u:=b14ac s
  have stack:=st.registers.1
  have mem(x:Word):u.getMem x=if x=sp+8 then 512#64 else s.getMem x:=by
    simp only [u,b14ac,Result.toState_getMem,b14acSym.res,memEval,Addr.eval,E.eval,BinOp.eval,stack];rfl
  have reg:RegsPreserved [.x10,.x22,.x24] s u:=SymState.regsPreserved (st:=b14acSym.res.st) (by decide) s _
  have core:=fixed st (fun q h=>reg q (by revert h;cases q <;>decide)) mem
  have A:=b14ac_steps s pc (by simp [Result.obligs,b14acSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;>decide)
  have B:=b15cc_steps u (by rfl) (by trivial)
  exact ⟨_,A.trans B,finish initial core full (fun x _ hi=>by rw [mem,if_neg (pool_ne x hi)])
     rfl rfl (fun h=>False.elim (h rfl))⟩

theorem lower_exit {base s:MachineState}{sk:SecretKey}{p:Position}{k:Fin 4}{tape:List Dig}
    (initial:Input base sk p k)(st:Core base s p k)(full:Groups.Full s (route p) k tape (Groups.count (route p) k))
    (non:k.val≠3)(regs:Low s (route p) k (Groups.count (route p) k)):∃t,Steps signImage s 7 7 t ∧
       ∀bill:ExecCost,bill.cycles≤250000000→Output base t p k tape bill:=by
  let u:=b15c8 s
  have stack:=st.registers.1
  have mem(x:Word):u.getMem x=if x=sp+8 then s.getReg .x24 else s.getMem x:=by
    simp only [u,b15c8,Result.toState_getMem,b15c8Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,stack];rfl
  have core:=fixed (u:=u) st (fun q _=>by cases q <;>rfl) mem
  have A:=b15c8_steps s (by simpa using regs.pc) (by simp [Result.obligs,b15c8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stack] <;>decide)
  have B:=b15cc_steps u (by rfl) (by trivial)
  exact ⟨_,A.trans B,finish initial core full (fun x _ hi=>by rw [mem,if_neg (pool_ne x hi)])
    regs.leaves regs.depth (fun _=>by rw [mem,if_pos rfl,regs.leaves];simp [leafCount,non])⟩

#print axioms top_exit
#print axioms lower_exit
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
abbrev rwrd (r:Bool):Word:=if r then 1#64 else 0#64
abbrev roff (r:Bool):Word:=W (16*r.toNat)
abbrev koff (k:Fin 4):Word:=W (4*k.val)
abbrev hslot (r:Bool)(k:Fin 4):Word:=address (HH_offset+4*layer r k)
abbrev lslot (r:Bool)(k:Fin 4):Word:=address (LL_offset+4*layer r k)
abbrev firstFacts(r:Bool)(k:Fin 4):Facts:=[(.x11,rwrd r),(.x8,W k.val)]
abbrev secondFacts(r:Bool)(k:Fin 4):Facts:=[(.x10,roff r),(.x12,koff k)]
abbrev shapeFacts(r:Bool)(k:Fin 4):Facts:=[(.x10,W (params r k.val).len),(.x22,W (params r k.val).height)]
theorem fact₁ : ∀r:Bool,∀k:Fin 4,let f:=firstFacts r k
 evaluate f (b14c0Sym.res.st.regs.get .x11)=some (hslot r k) ∧
 evaluate f (b14c0Sym.res.st.regs.get .x10)=some (roff r) ∧
 evaluate f (b14c0Sym.res.st.regs.get .x12)=some (koff k) ∧
 accessValid (hslot r k) 4=true ∧ accessValid (lslot r k) 4=true ∧
 evaluate (secondFacts r k) (b14dcSym.res.st.regs.get .x10)=some (lslot r k):=by decide +kernel

theorem fact₂ : ∀r:Bool,∀k:Fin 4,k.val≠3 → let f:=shapeFacts r k
 evaluate f b14f0Sym.res.pc=some 0x1504#64 ∧
 evaluate f (b14f0Sym.res.st.regs.get .x21)=some (W (Groups.count r k)) ∧
 evaluate f (b14f0Sym.res.st.regs.get .x24)=some (W (leafCount r k.val)) ∧
 evaluate [(.x8,W k.val)] (b1504Sym.res.st.regs.get .x25)=some (W (45+256*k.val)) ∧
 (params r k.val).height<2^31 ∧ (params r k.val).len<2^31:=by decide +kernel

theorem word32 (v:BitVec 32)(m:Nat)(hm:m<2^31)(h:v.toNat=m):v.signExtend 64=W m:=by
 have hv:v=BitVec.ofNat 32 m:=by
  apply BitVec.eq_of_toNat_eq;rw [h,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : m<2^32)]
 rw [hv];exact LimbDivision.signed32 _ hm

theorem same_core {s t:MachineState} (regs:RegsPreserved [.x9,.x10,.x11,.x12,.x18,.x21,.x22,.x23,.x24,.x25,.x27] s t):
 ∀q∈preserved,t.getReg q=s.getReg q:=by
 intro q h;apply regs;cases q <;>simp [preserved] at *
abbrev changed:List Reg:=[.x9,.x10,.x11,.x12,.x18,.x21,.x22,.x23,.x24,.x25,.x27]

#print axioms fact₂
end LowStart
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.LowStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical Signer.Block Parameters
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
theorem zeroImm(x:Word):x+signExtend12 0#12=x:=by rw [show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
theorem hRead (a:MachineState)(r:Bool)(k:Fin 4)(nk:k.val≠3)(pc:a.pc=0x14d8#64)
 (adr:a.getReg .x11=hslot r k)(ro:rodata a):
 ∃b,Steps signImage a 1 1 b ∧ b.pc=0x14dc#64 ∧ b.getReg .x22=W (params r k.val).height ∧
 RegsPreserved [.x22] a b ∧ ∀q,b.getMem q=a.getMem q:=by
 let b:=b14d8 a
 have step:=b14d8_steps a pc (by rw [zeroImm,adr];exact (fact₁ r k).2.2.2.1)
 have hh:b.getReg .x22=W (params r k.val).height:=by
  change (a.getWord32 (a.getReg .x11+signExtend12 0#12)).signExtend 64=_
  rw [zeroImm,adr]
  exact word32 _ _ (fact₂ r k nk).2.2.2.2.1 (layout_loaded ro r k).2.1
 refine ⟨b,step,by change a.pc+4=_;rw [pc];rfl,hh,?_,fun _=>rfl⟩
 intro q h;change ((a.setReg .x22 _).setPC _).getReg q=_
 rw [MachineState.getReg_setPC];exact setReg_regsPreserved (clob:=[.x22]) (rd:=.x22) (by decide) a _ q h

theorem lRead (a:MachineState)(r:Bool)(k:Fin 4)(nk:k.val≠3)(pc:a.pc=0x14ec#64)
 (adr:a.getReg .x10=lslot r k)(ro:rodata a):
 ∃b,Steps signImage a 1 1 b ∧ b.pc=0x14f0#64 ∧ b.getReg .x10=W (params r k.val).len ∧
 RegsPreserved [.x10] a b ∧ ∀q,b.getMem q=a.getMem q:=by
 let b:=b14ec a
 have step:=b14ec_steps a pc (by rw [zeroImm,adr];exact (fact₁ r k).2.2.2.2.1)
 have ll:b.getReg .x10=W (params r k.val).len:=by
  change (a.getWord32 (a.getReg .x10+signExtend12 0#12)).signExtend 64=_
  rw [zeroImm,adr]
  exact word32 _ _ (fact₂ r k nk).2.2.2.2.2 (layout_loaded ro r k).1
 refine ⟨b,step,by change a.pc+4=_;rw [pc];rfl,ll,?_,fun _=>rfl⟩
 intro q h;change ((a.setReg .x10 _).setPC _).getReg q=_
 rw [MachineState.getReg_setPC];exact setReg_regsPreserved (clob:=[.x10]) (rd:=.x10) (by decide) a _ q h
#print axioms hRead
#print axioms lRead
end ShrincsGolfCandidate.Caps2833.Signer.Stage.LowStart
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
theorem fetchHeight (s:MachineState)(r:Bool)(k:Fin 4)(nk:k.val≠3)(pc:s.pc=0x14c0#64)
 (rv:s.getReg .x11=rwrd r)(kv:s.getReg .x8=W k.val)(ro:rodata s):
 ∃t,Steps signImage s 7 7 t ∧ t.pc=0x14dc#64 ∧ t.getReg .x10=roff r ∧ t.getReg .x12=koff k ∧
 t.getReg .x22=W (params r k.val).height ∧ RegsPreserved changed s t ∧ ∀q,t.getMem q=s.getMem q := by
 let a:=b14c0 s
 have fa:Holds s (firstFacts r k):=holds_cons rv (holds_cons kv (holds_nil _))
 obtain ⟨av,ar,ak,va,_,_⟩:=fact₁ r k
 have am:a.getReg .x11=hslot r k:=regval _ _ fa _ _ _ av
 have ls₁:=b14c0_steps s pc (by trivial)
 have aro:rodata a:=fun x lo hi=>(show a.getMem x=s.getMem x from rfl).trans (ro x lo hi)
 obtain ⟨t,load,pct,hh,keep,mem⟩:=hRead a r k nk (by rfl) am aro
 have ar0:RegsPreserved changed s a:=SymState.regsPreserved (st:=b14c0Sym.res.st) (by decide) s _
 exact ⟨t,ls₁.trans load,pct,(keep _ (by decide)).trans (regval _ _ fa _ _ _ ar),
   (keep _ (by decide)).trans (regval _ _ fa _ _ _ ak),hh,ar0.trans keep (fun _ h=>h) (by intro q mem;simp only [List.mem_singleton] at mem;subst q;decide),fun q=>(mem q).trans (show a.getMem q=s.getMem q from rfl)⟩
#print axioms fetchHeight
end LowStart
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end
