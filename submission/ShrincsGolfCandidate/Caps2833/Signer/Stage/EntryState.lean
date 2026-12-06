import ShrincsGolfCandidate.Caps2833.Signer.GrindIngress
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.Signer.SignParamMemory
import ShrincsGolfCandidate.Caps2833.PacketKeygenCall
import ShrincsGolfCandidate.Caps2833.KG.LeafLive

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev entry (s:MachineState):=b11c4 (b1194 s)
abbrev preserved:List Reg:=[.x2,.x8,.x19,.x20,.x26]
structure Core (s t:MachineState)(pos:Logical.Position)(k:Fin 4):Prop where
  registers:t.getReg .x2=sp ∧ t.getReg .x8=.ofNat 64 k.val ∧ t.getReg .x19=.ofNat 64 (treeId pos k) ∧
    t.getReg .x20=0xdffef8#64 ∧ t.getReg .x26=.ofNat 64 (leafId pos k)
  spills(q:Reg)(off:Nat)(loc:slot q=some off):t.getMem (sp+BitVec.ofNat 64 off)=s.getReg q
  rate:t.getMem (sp+16)=if route pos then 1#64 else 0#64
  frame(x:Word)(hx:safe x):t.getMem x=s.getMem x

theorem Core.move {s t u:MachineState}{pos:Position}{k:Fin 4}(h:Core s t pos k)
    (regs:∀r∈preserved,u.getReg r=t.getReg r)
    (frame:∀x,safe x ∨ x=sp+16 ∨ (sp.toNat+120≤x.toNat ∧ x.toNat<sp.toNat+224)→u.getMem x=t.getMem x):
    Core s u pos k:=by
  refine ⟨⟨(regs _ (by decide)).trans h.registers.1,(regs _ (by decide)).trans h.registers.2.1,
     (regs _ (by decide)).trans h.registers.2.2.1,(regs _ (by decide)).trans h.registers.2.2.2.1,
     (regs _ (by decide)).trans h.registers.2.2.2.2⟩,?_,(frame _ (.inr (.inl rfl))).trans h.rate,
     fun x hx=>(frame _ (.inl hx)).trans (h.frame x hx)⟩
  intro q n loc;apply Eq.trans (frame _ (.inr (.inr ?_))) (h.spills q n loc)
  cases q <;> simp only [slot,Option.some.injEq,reduceCtorEq] at loc <;> subst n <;> decide

end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem first_format (s:MachineState)(stack:s.getReg .x2=0xdffe70#64)(q:Word):
  (b1194 s).getMem q=
    if q=sp+136#64 then s.getReg .x25 else
    if q=sp+144#64 then s.getReg .x24 else
    if q=sp+152#64 then s.getReg .x23 else
    if q=sp+160#64 then s.getReg .x22 else
    if q=sp+168#64 then s.getReg .x21 else
    if q=sp+176#64 then s.getReg .x20 else
    if q=sp+184#64 then s.getReg .x19 else
    if q=sp+192#64 then s.getReg .x18 else
    if q=sp+200#64 then s.getReg .x9 else
    if q=sp+208#64 then s.getReg .x8 else
    if q=sp+216#64 then s.getReg .x1 else
    s.getMem q:=by
  simp only [b1194,Result.toState_getMem,b1194Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,stack]
  rfl
theorem last_format (s:MachineState)(stack:s.getReg .x2=sp)(q:Word):
  (b11c4 s).getMem q=
    if q=sp+16#64 then s.getReg .x11 else
    if q=sp+120#64 then s.getReg .x27 else
    if q=sp+128#64 then s.getReg .x26 else
    s.getMem q:=by
  simp only [b11c4,Result.toState_getMem,b11c4Sym.res,memEval,Addr.eval,E.eval,BinOp.eval,stack]
theorem space (s:MachineState)(stack:s.getReg .x2=0xdffe70#64):(b1194 s).getReg .x2=sp:=by
  change s.getReg .x2+0xffffffffffffff20#64=_;rw [stack];rfl
theorem saved (s:MachineState)(stack:s.getReg .x2=0xdffe70#64)(r:Reg)(n:Nat)(loc:slot r=some n):
  (entry s).getMem (sp+BitVec.ofNat 64 n)=s.getReg r:=by
  rw [entry,last_format _ (space s stack),first_format _ stack]
  cases r <;>simp [slot] at loc <;>subst n <;>rfl
theorem route_slot (s:MachineState)(stack:s.getReg .x2=0xdffe70#64):
  (entry s).getMem (sp+16)=s.getReg .x11:=by
  rw [entry,last_format _ (space s stack)];rfl
theorem outside_entry(s:MachineState)(stack:s.getReg .x2=0xdffe70#64)(x:Word)(hx:safe x):
  (entry s).getMem x=s.getMem x:=by
  have off(o:Word)(small:o.toNat<224):x≠sp+o:=by
    intro eq;have away:=hx.2.2;rw [eq,BitVec.toNat_add,show sp.toNat=14679440 from rfl,Nat.mod_eq_of_lt (by omega)] at away;omega
  rw [entry,last_format _ (space s stack),first_format _ stack]
  repeat' rw [if_neg (off _ (by decide))]
#print axioms saved
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Signer.Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem enter (s:MachineState)(sk:SecretKey)(p:Position)(k:Fin 4)(h:Input s sk p k):
  Steps signImage s 21 21 (entry s) ∧ (entry s).pc=(if k.val=3 then 0x11e8#64 else 0x14c0#64) ∧
    Core s (entry s) p k ∧ (entry s).getReg .x11=(if route p then 1#64 else 0#64):=by
  let a:=b1194 s
  have aspace:a.getReg .x2=sp:=by change s.getReg .x2+0xffffffffffffff20#64=_;rw [h.sp];rfl
  have A:=b1194_steps s h.pc (by simp [Result.obligs,b1194Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.sp] <;> decide)
  have B:=b11c4_steps a (by rfl) (by simp [Result.obligs,b11c4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,aspace] <;> decide)
  have pc:(entry s).pc=(if k.val=3 then 0x11e8#64 else 0x14c0#64):=by
    change (if s.getReg .x12 != 3#64 then 0x14c0#64 else 0x11e8#64)=_;rw [h.layer];fin_cases k <;> decide
  exact ⟨A.trans B,pc,⟨⟨aspace,h.layer,h.subtree,h.root,h.selected⟩,saved s h.sp,(route_slot s h.sp).trans h.route,outside_entry s h.sp⟩,h.route⟩
#print axioms enter
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Static
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketContract PacketModel
open WotsRank.Memory WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 16384

private def group (i:Fin 3):Nat:=#[512,44,296].getD i.val 512
private def off (i:Fin 3):Nat:=#[429348,429404,429452].getD i.val 0

private theorem values (i:Fin 3):∀j:Fin (PacketAlgorithm.boundWidth (group i)),
  Parameters.address (off i+4*j.val)=signTables (group i)+BitVec.ofNat 64 (4*j.val) ∧
  Parameters.rom (off i+4*j.val) 32=limit (group i)/limbBase^j.val%limbBase ∧
  (off i+4*j.val)%4=0 ∧ off i+4*j.val+4≤439936:=by
  fin_cases i <;> decide +kernel

theorem limits {s:MachineState}(ro:rodata s)(g:Nat)(ok:g=512 ∨ g=44 ∨ g=296) : ThresholdAt s (signTables g) g:=by
  obtain ⟨i,id⟩:∃i:Fin 3,group i=g:=by rcases ok with rfl|rfl|rfl;exact ⟨0,rfl⟩;exact ⟨1,rfl⟩;exact ⟨2,rfl⟩
  subst g;intro j hj
  obtain ⟨addr,v,al,ub⟩:=values i ⟨j,hj⟩
  exact addr ▸ (Parameters.get32 ro _ al ub).trans v

theorem magicData {s:MachineState}(ro:rodata s):s.getMem 0xffc668#64=BitVec.ofNat 64 magic:=by
  apply BitVec.eq_of_toNat_eq
  exact (Parameters.get64 ro 425192 (by decide) (by decide)).trans (by decide +kernel)

theorem len {s:MachineState}(ro:rodata s)(r:Bool)(k:Fin 4):
  (s.getWord32 (SignLeaf.LeafPrologue.lenSlot r k)).toNat=(params r k.val).len:=by
  have eq:Parameters.address (Parameters.LL_offset+4*Parameters.layer r k)=SignLeaf.LeafPrologue.lenSlot r k:=by cases r <;> fin_cases k <;> decide
  exact eq ▸ (Parameters.layout_loaded ro r k).1

theorem cap {s:MachineState}(ro:rodata s)(r:Bool)(k:Fin 4)(j:Nat)(lim:j<(params r k.val).len):
  (s.getWord32 (SignLeaf.Private.capAt (SignLeaf.LeafBegin.capSrc r k) j)).toNat=(params r k.val).cap j:=by
  have max:∀r:Bool,∀k:Fin 4,(params r k.val).len≤23:=by decide +kernel
  let i:Fin 23:=⟨j,lt_of_lt_of_le lim (max r k)⟩
  have eq:∀r:Bool,∀k:Fin 4,∀i:Fin 23,Parameters.address (Parameters.CAP_offset+4*(23*(Parameters.layer r k)+i.val))=
    SignLeaf.Private.capAt (SignLeaf.LeafBegin.capSrc r k) i.val:=by decide +kernel
  exact eq r k i ▸ Parameters.cap_loaded ro r k i lim
#print axioms limits
#print axioms cap
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Static
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage.Groups
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical PacketContract PacketModel
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev C:=KG.Cohorts.Cohort
def count (r:Bool)(k:Fin 4):Nat:=if k.val=3 then 14 else leafCount r k.val*(params r k.val).len/512
def desc (k:Fin 4)(i:Nat):C:=if k.val=3 then KG.Cohorts.cohort i else ⟨512,512*i,258*i⟩
def dest (k:Fin 4)(i:Nat):Word:=.ofNat 64 (0x220000+24*(desc k i).firstLabel)
def gval (k:Fin 4)(i j:Nat)(tape:List Dig):Nat:=node (desc k i).size (fun q=>tape[(desc k i).firstQuery+q]?.getD 0) j

theorem size (r:Bool)(k:Fin 4):count r k≤46 ∧ 0<count r k:=by cases r <;> fin_cases k <;> decide
theorem geom {r:Bool}{k:Fin 4}{i:Nat}(used:i<count r k):
   (let c:=desc k i;c.size=512 ∨ c.size=44 ∨ c.size=296) ∧
   (desc k i).firstLabel+(desc k i).size≤23552 ∧ (desc k i).firstQuery+physicalCount (desc k i).size≤tapeLength r k.val:=by
  have sm:=size r k
  let j:Fin 46:=⟨i,by omega⟩
  have check:∀r:Bool,∀k:Fin 4,∀j:Fin 46,j.val<count r k→
    ((desc k j.val).size=512 ∨ (desc k j.val).size=44 ∨ (desc k j.val).size=296) ∧ (desc k j.val).firstLabel+(desc k j.val).size≤23552 ∧
    (desc k j.val).firstQuery+physicalCount (desc k j.val).size≤tapeLength r k.val:=by decide +kernel
  exact check r k j used

theorem before {r:Bool}{k:Fin 4}{u i:Nat}(a:u < i)(b:i<count r k):
 (desc k u).firstLabel+(desc k u).size≤(desc k i).firstLabel ∧
 (desc k u).firstQuery+physicalCount (desc k u).size≤(desc k i).firstQuery:=by
  by_cases top:k.val=3
  · have sizeI:i<14:=by simpa only [count,if_pos top] using b
    have chk:∀u i:Fin 14,u.val < i.val→(KG.Cohorts.cohort u.val).firstLabel+(KG.Cohorts.cohort u.val).size≤(KG.Cohorts.cohort i.val).firstLabel ∧
      (KG.Cohorts.cohort u.val).firstQuery+physicalCount (KG.Cohorts.cohort u.val).size≤(KG.Cohorts.cohort i.val).firstQuery:=by decide +kernel
    simpa only [desc,if_pos top] using chk ⟨u,by omega⟩ ⟨i,sizeI⟩ a
  · simp only [desc,if_neg top,show physicalCount 512=258 from rfl];omega

def Full (s:MachineState)(r:Bool)(k:Fin 4)(xs:List Dig)(completed:Nat):Prop:=
 ∀i,i<completed→∀j,j<(desc k i).size→∀b:Fin 3,s.getMem (PacketContract.slot (dest k i) j b.val)=field (gval k i j xs) b.val

theorem address {r:Bool}{k:Fin 4}{i j:Nat}(use:i<count r k)(live:j<(desc k i).size)(b:Fin 3):
  (PacketContract.slot (dest k i) j b.val).toNat=0x220000+24*((desc k i).firstLabel+j)+8*b.val:=by
  have bounds:=(geom use).2.1;have:=b.isLt
  simp only [PacketContract.slot,dest,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem append_group {s t:MachineState}{r:Bool}{k:Fin 4} (prior news:List Dig)(i:Nat)(used:i<count r k)(len:prior.length=(desc k i).firstQuery)
    (prepared:Full s r k prior i)
    (decoded:Result s t (desc k i).size (dest k i) 0xdff930#64 (fun j=>news[j]?.getD 0)) :
    Full t r k (prior++news) (i+1):=by
  intro u earlier j active b
  by_cases same:u=i
  · subst u;rw [decoded.nodes _ active b]
    apply congrArg (fun x=>field x b.val)
    apply KG.PoolTranscript.node_eq
    intro q h;rw [List.getElem?_append_right (by omega : prior.length≤(desc k i).firstQuery+q),show (desc k i).firstQuery+q-prior.length=q by omega]
  · have old:u < i:=by omega
    obtain ⟨le,qe⟩:=before old used
    have prev:u<count r k:=by omega
    have oldword:=prepared u old j active b
    have lim:=(geom used).2.1;have prv:=(geom prev).2.1;have bz:=b.isLt
    have loc:(dest k i).toNat=0x220000+24*(desc k i).firstLabel:=Nat.mod_eq_of_lt (by omega)
    have kept:=decoded.unchanged (PacketContract.slot (dest k u) j b.val)
      (Or.inl (by rw [address prev active b,loc];omega))
      (Or.inl (by rw [address prev active b];change _<0xdff930;omega))
    rw [kept,oldword];apply congrArg (fun x=>field x b.val)
    apply KG.PoolTranscript.node_eq;intro q h
    rw [List.getElem?_append_left (by omega:(desc k u).firstQuery+q<prior.length)]

theorem keep {s t:MachineState}{r:Bool}{k:Fin 4}{xs:List Dig}{i:Nat}(bound:i≤count r k)(done:Full s r k xs i)
  (frame:∀x:Word,0x220000≤x.toNat→x.toNat<0x2b0000→t.getMem x=s.getMem x): Full t r k xs i:=by
  intro u hu j hj b
  have used:u<count r k:=by omega
  have lim:=(geom used).2.1
  have nb:=b.isLt
  rw [frame _ (by rw [address used hj b];omega) (by rw [address used hj b];omega)];exact done u hu j hj b
#print axioms append_group
end ShrincsGolfCandidate.Caps2833.Signer.Stage.Groups
end
