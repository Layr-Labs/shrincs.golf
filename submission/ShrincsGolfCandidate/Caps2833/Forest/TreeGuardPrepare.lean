import ShrincsGolfCandidate.Caps2833.Forest.SignerRowsWriteTest0
import ShrincsGolfCandidate.Caps2833.Forest.TreeTableData
import ShrincsGolfCandidate.Caps2833.Forest.InnerSideChain
import ShrincsGolfCandidate.Caps2833.Forest.TreeBlocks.Child0
import ShrincsGolfCandidate.Caps2833.Forest.SignerRowsBranch
import ShrincsGolfCandidate.Caps2833.Forest.SignerRowsWriteFacts

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardIngress
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical TreeBlocks.Block
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
abbrev tag(r:Fin 12)(o i:Nat) := 4+256*r.val+4096*o+i*2^20
abbrev start(r:Fin 12)(gs:Array Nat)(o i:Nat):=TreeInputs.get gs (TreeInputs.guardId r o i)
abbrev rawSlot(d:Decoded)(r:Fin 12)(o:Nat):Word:=if TreeTable.ownerMatch d r o then TreeTable.slotPtr r else 0
abbrev tap(d:Decoded)(r:Fin 12):=guardCap d.route r-dig d r
abbrev slot (d:Decoded)(r:Fin 12)(o i:Nat):Option (Fin 49):=
 if o=ownerAt d r ∧ i=d.leaves r then some ⟨offset r,(by decide +kernel : ∀j:Fin 12,offset j<49) r⟩ else none
abbrev readyChanges:List Reg:=[.x5,.x6,.x7,.x8,.x16,.x28,.x29,.x30,.x31]
structure Input (s:MachineState)(d:Decoded)(r:Fin 12)(n:Fin 5)(o i:Nat):Prop where
 pc:s.pc=0x3b20#64
 sp:s.getReg .x2=TreeFrame.frameSp n
 own:s.getMem (TreeFrame.cell n 88)=w o
 four:s.getReg .x7=4#64
 short:s.getReg .x16=flag r
 ix:s.getReg .x14=w i
 caps:s.getReg .x6=TreeTable.capAddr d.route r
 digits:s.getReg .x5=TreeTable.digitsAddr r
 leaf:s.getReg .x17=w (d.leaves r)
 row:s.getReg .x10=w (256*r.val)
 owner:s.getReg .x11=w (4096*o)
 matchSlot:s.getReg .x12=rawSlot d r o
 ptr:s.getReg .x22=0x1b00d8#64
 mask:s.getReg .x21=0x1ffffffffffff#64
 coef:s.getReg .x23=22193#64

theorem mat_congr {s t:MachineState}(d:Decoded)(m:TreeTable.Material s d)(mem:∀a,t.getMem a=s.getMem a):
 TreeTable.Material t d:=by
 have byte (q:Word):t.getByte q=s.getByte q:=by unfold MachineState.getByte;rw [mem]
 have word (q:Word):t.getWord32 q=s.getWord32 q:=by unfold MachineState.getWord32;rw [mem]
 exact ⟨⟨(word _).trans m.height,(word _).trans m.owner,(word _).trans m.route,
  fun r=>(word _).trans (m.owners r),fun r=>(word _).trans (m.leaves r),fun r=>(word _).trans (m.offsets r),
  fun r k=>(byte _).trans (m.digits r k),(mem _).trans m.position⟩,fun r=>(byte _).trans (m.shape r),fun r k=>(byte _).trans (m.caps r k)⟩

theorem prepare (s:MachineState)(d:Decoded)(r:Fin 12)(n:Fin 5)(o:Fin 256)(i:Fin 16)(gs next:Array Nat)
 (env:Input s d r n o i)(rom:TreeInputs.Input s d r next gs)(owner:o.val<nOwners d r)(ix:i.val<2^rowDepth r)
 (on:guarded r=true)(fits:dig d r≤guardCap d.route r):
 ∃t,Steps signImage s 23 26 t ∧ t.pc=0x3b7c#64 ∧ t.getReg .x8=w (guardCap d.route r) ∧ t.getReg .x6=w (dig d r) ∧
 t.getReg .x16=w (i.val*2^20) ∧ TreeChain.valAt true t (start r gs o i) ∧ RegsPreserved readyChanges s t ∧ ∀q,t.getMem q=s.getMem q:=by
 obtain ⟨A,ap,adr,jshift,depth,areg,am⟩:=locate s r n o i env.pc env.sp env.own env.four env.short env.ix
 let a:=b3b20 s
 let b:=b3b4c a
 have small:TreeInputs.guardId r o i<4096:=by have ho:=o.isLt;have hi:=i.isLt;unfold TreeInputs.guardId rowDepth;split <;>omega
 obtain ⟨z0,z1,z2⟩:=rom.guard o owner i ix on
 have raw:TreeInputs.guardAt a (TreeInputs.guardAddr (TreeInputs.guardId r o i)) (start r gs o i):=
  ⟨(am _).trans z0,(am _).trans z1,(am _).trans z2⟩
 obtain ⟨B,bp,lo,mid,high,scaled,cp,breg,bm⟩:=label a r d.route i _ small _ (rom.guardBound o owner i ix on) ap adr raw
   jshift depth ((areg .x6 (by decide)).trans env.caps)
 have ab:RegsPreserved readyChanges s b:=areg.trans breg (by intro q;cases q <;>decide) (by intro q;cases q <;>decide)
 have dd:b.getReg .x30=w (rowDepth r):=(breg _ (by decide)).trans depth
 have dp:b.getReg .x5=TreeTable.digitsAddr r:=((breg _ (by decide)).trans (areg _ (by decide))).trans env.digits
 obtain ⟨t,C,p,cap,digit,cr,cm⟩:=caps b d r on fits bp cp dp dd (mat_congr d rom.data (fun q=>(bm q).trans (am q)))
 exact ⟨t,(A.trans B).trans C,p,cap,digit,(cr _ (by decide)).trans scaled,
  ⟨(cr _ (by decide)).trans lo,(cr _ (by decide)).trans mid,(cr _ (by decide)).trans high⟩,
  ab.trans cr (fun _ h=>h) (by intro q;cases q <;>decide),fun q=>(cm q).trans ((bm q).trans (am q))⟩
#print axioms prepare
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardIngress
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeLeafChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
open TreeInputs TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem owners (d:Decoded)(r:Fin 12):nOwners d r≤256:=by
  simp only [nOwners];split <;> first | split | skip
  all_goals cases d.route <;>decide
theorem indices (r:Fin 12):2^(rowDepth r)≤16:=by decide +revert +kernel

private theorem scaleOwner (o:Fin 256):((w o.val <<< 60) >>> 56)=w ((o.val%16)*16):=by decide +revert +kernel
private theorem parity (r:Fin 12):
  let bit:=(w r.val ^^^ 0xffffffffffffffff#64) &&& 1#64
  (bit <<< 12 ||| bit <<< 11)=w (6144*((r.val+1)%2)):=by decide +revert +kernel
private theorem scaleChild(i:Fin 256):rv64_mulhu (w i.val <<< 32) 0x1800000000#64=w (24*i.val):=by decide +revert +kernel

private theorem space (q:Fin 2)(i:Fin 256):
  let a:=w (0x680000+6144*q.val+24*i.val)
  a.toNat%8=0 ∧ accessValid a 8=true ∧ accessValid (a+8#64) 8=true ∧ accessValid (a+16#64) 8=true:=by
  decide +revert +kernel

abbrev looseRegs:List Reg:=[.x13,.x15,.x24,.x28]
abbrev plainRegs:List Reg:=[.x7,.x10,.x13,.x15,.x16,.x24,.x28,.x29]
abbrev Observed(s:MachineState)(x:Nat):Prop:=
 s.getReg .x15=nodeLo x ∧ s.getReg .x24=nodeMiddle x false ∧ s.getReg .x13=nodeHigh x false

theorem fetch (s:MachineState)(r:Fin 12)(o j:Nat)(child:Nat)
    (pc:s.pc=0x3acc#64)(row:s.getReg .x31=w r.val)(index:s.getReg .x14=w j)
    (owner:s.getMem (s.getReg .x2+88#64)=w o)(ownerSmall:o<256)(indexSmall:j<16)
    (valid:accessValid (s.getReg .x2+88#64) 8=true)
    (old:Inner.NodeMem s (previous r (childId o j)) child):
    let t:=b3b0c (b3af0 (b3acc s))
    Steps signImage s 21 24 t ∧ t.pc=(if r.val=5 then 0x3b20#64 else 0x3c74#64) ∧ Observed t child ∧
      RegsPreserved looseRegs s t ∧ ∀a,t.getMem a=s.getMem a:=by
  let a:=b3acc s
  let b:=b3af0 a
  obtain ⟨hl,hm,hh⟩:=old
  have small:childId o j<256:=by have:=Nat.mod_lt o (by decide : 0<16);dsimp [childId];omega
  have A:=b3acc_steps s pc (by simpa [Result.obligs,b3accSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using valid)
  have parityReg:a.getReg .x13=w (6144*((r.val+1)%2)):=by
    simp only [a,b3acc,Result.toState_getReg,b3accSym.res,RegFile.get,E.eval,BinOp.eval,row]
    exact parity r
  have cursor:a.getReg .x28=w (childId o j):=by
    change (((s.getMem (s.getReg .x2+88#64)) <<< (60:Nat)) >>> (56:Nat))+s.getReg .x14=_
    rw [owner,index,scaleOwner ⟨o,ownerSmall⟩];exact (BitVec.ofNat_add _ _).symm
  have B:=b3af0_steps a (by rfl) (by trivial)
  have ptr:b.getReg .x13=previous r (childId o j):=by
    simp only [b,b3af0,Result.toState_getReg,b3af0Sym.res,RegFile.get,E.eval,BinOp.eval,parityReg,cursor]
    change (w (6144*((r.val+1)%2))+0x680000#64)+rv64_mulhu (w (childId o j) <<< 32) 0x1800000000#64=_
    rw [scaleChild ⟨_,small⟩]
    change (w (6144*((r.val+1)%2))+w 0x680000)+w (24*childId o j)=_
    simp only [←BitVec.ofNat_add,previous,Nat.add_comm (6144*((r.val+1)%2)) 0x680000]
  obtain ⟨al,v0,v8,v16⟩:=space ⟨(r.val+1)%2,Nat.mod_lt _ (by decide)⟩ ⟨childId o j,small⟩
  have C:=b3b0c_steps b (by rfl) (by
    simpa only [Result.obligs,b3b0cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,BitVec.add_zero] using And.intro v16 (And.intro v8 v0))
  have guards:(b3b0c b).pc=(if r.val=5 then 0x3b20#64 else 0x3c74#64):=by
    change (if s.getReg .x31 != 5#64 then _ else _)=_;rw [row];fin_cases r <;>rfl
  have read:Observed (b3b0c b) child:=by
    dsimp only [Observed];simp only [b3b0c,Result.toState_getReg,b3b0cSym.res,RegFile.get,E.eval,Addr.eval,ptr,BitVec.add_zero]
    exact ⟨hl,hm,hh⟩
  have keep:RegsPreserved looseRegs s (b3b0c b):=by
    have X:RegsPreserved looseRegs s a:=SymState.regsPreserved (st:=b3accSym.res.st) (by decide) s _
    have Y:RegsPreserved looseRegs a b:=SymState.regsPreserved (st:=b3af0Sym.res.st) (by decide) a _
    have Z:RegsPreserved looseRegs b (b3b0c b):=SymState.regsPreserved (st:=b3b0cSym.res.st) (by decide) b _
    exact fun q h=>(Z q h).trans ((Y q h).trans (X q h))
  exact ⟨(A.trans B).trans C,guards,read,keep,fun _=>rfl⟩

#print axioms fetch
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeLeafChild
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev Wide (s t:MachineState):=MemEqOutside rowRanges s t
abbrev Unchanged (s t:MachineState):=∀a,t.getMem a=s.getMem a
theorem no_writes {s t:MachineState} (eq:Unchanged s t) (xs:List (Nat×Nat)):MemEqOutside xs s t:=fun q _=>eq q
structure Inputs (s:MachineState) (sk:SecretKey)(d:Decoded):Prop where
 fs:DecodedState s d
 ro:Signer.rodata s
 key:KeyAt s sk
def far (a:Word):Bool:=rowRanges.all (fun z=>decide (a.toNat<z.1 ∨ z.2≤a.toNat))
theorem safe {s t:MachineState}(f:Wide s t)(q:Word)(h:far q=true):t.getMem q=s.getMem q:=
 f _ (fun z hz=>of_decide_eq_true (List.all_eq_true.mp h z hz))
theorem Inputs.keep {s t:MachineState}{sk:SecretKey}{d:Decoded}(h:Inputs s sk d)(F:Wide s t):Inputs t sk d:=by
 have u32 (a:Word)(ha:far (alignToDword a)=true):t.getWord32 a=s.getWord32 a:=by unfold MachineState.getWord32;rw [safe F _ ha]
 have u8 (a:Word)(ha:far (alignToDword a)=true):t.getByte a=s.getByte a:=by unfold MachineState.getByte;rw [safe F _ ha]
 have B:∀(j:Fin 12)(k:Fin 5),
  far (alignToDword (0x1b000c#64+w (4*j.val)))=true ∧ far (alignToDword (0x1b003c#64+w (4*j.val)))=true ∧
  far (alignToDword (0x1b006c#64+w (4*j.val)))=true ∧ far (alignToDword (0x1b009c#64+w (5*j.val+k.val)))=true:=by decide +kernel
 refine ⟨⟨(u32 _ (by decide)).trans h.fs.height,(u32 _ (by decide)).trans h.fs.owner,(u32 _ (by decide)).trans h.fs.route,
   fun j=>(u32 _ (B j 0).1).trans (h.fs.owners j),fun j=>(u32 _ (B j 0).2.1).trans (h.fs.leaves j),
   fun j=>(u32 _ (B j 0).2.2.1).trans (h.fs.offsets j),fun j k=>(u8 _ (B j k).2.2.2).trans (h.fs.digits j k),
   (safe F _ (by decide)).trans h.fs.position⟩,?_,⟨(safe F _ (by decide)).trans h.key.1,(safe F _ (by decide)).trans h.key.2⟩⟩
 intro a lo hi
 apply Eq.trans (F a ?_) (h.ro _ lo hi)
 have base:dataBase signImage=16337280:=sign_dataBase
 rw [base] at lo
 intro z hz;simp only [rowRanges,List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl|rfl|rfl|rfl <;>right <;>omega
theorem guard_wide {s t:MachineState}(f:MemEqOutside guardRanges s t):Wide s t:=by
 apply f.mono;intro a out z hz
 have H:=out (0xdffea0-5*432,0xdfff98) (by decide)
 simp only [guardRanges,List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl|rfl
 · exact out _ (by decide)
 · exact out _ (by decide)
 · dsimp at H ⊢;omega
theorem tree_wide {s t:MachineState}(f:MemEqOutside (TreeCall.writes 0) s t):Wide s t:=by
 apply f.mono;intro a out z hz
 have stack:=out (0xdffea0-5*432,0xdfff98) (by decide)
 change z∈[(0xdffea0-5*432,0xdffea0),(0xdfff58,0xdfff70),(0x190000,0x190498)] at hz
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl|rfl
 · dsimp at stack ⊢;omega
 · dsimp at stack ⊢;omega
 · exact out _ (by decide)
theorem write_wide {s t:MachineState}(r i:Nat)(hi:i<256)(f:MemEqOutside (writeWindow r i) s t):Wide s t:=by
 apply f.mono;intro a out z hz
 have whole:=out (0x680000,0x683000) (by decide)
 rcases List.mem_singleton.mp hz with rfl
 dsimp at whole ⊢;omega
abbrev rootMem(s:MachineState)(r i:Nat)(a:Array Nat):Prop:=Inner.NodeMem s (bank r i) (TreeInputs.get a i)
theorem node_keep {s t:MachineState}{a:Word}{v:Nat}(n:Inner.NodeMem s a v)
 (m:∀k:Fin 3,t.getMem (a+w (8*k.val))=s.getMem (a+w (8*k.val))):Inner.NodeMem t a v:=by
 have z:=m 0;rw [show a+w (8*(0:Fin 3).val)=a from BitVec.add_zero _] at z
 exact ⟨z.trans n.1,(m 1).trans n.2.1,(m 2).trans n.2.2⟩
theorem addr_nat (r i k:Nat)(hi:i<256)(hk:k<3):
 (bank r i+w (8*k)).toNat=0x680000+6144*(r%2)+24*i+8*k:=by
 change (w (0x680000+6144*(r%2)+24*i)+w (8*k)).toNat=_
 rw [←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
theorem bank_write_keeps {s t:MachineState}(r i p j:Nat)(hi:i<256)(hj:j<256)(away:r%2≠p%2 ∨ i≠j)
 (f:MemEqOutside (writeWindow r i) s t) (v:Nat)(h:Inner.NodeMem s (bank p j) v):Inner.NodeMem t (bank p j) v:=by
 apply node_keep h;intro k;apply f;intro z hz
 rcases List.mem_singleton.mp hz with rfl
 rw [addr_nat _ _ _ hj k.isLt];dsimp only
 have hk:=k.isLt;omega
theorem bank_low_keeps {s t:MachineState}(p j:Nat)(hj:j<256)(m:∀a:Word,0x680000≤a.toNat→a.toNat<0x683000→t.getMem a=s.getMem a)
 (v:Nat)(h:Inner.NodeMem s (bank p j) v):Inner.NodeMem t (bank p j) v:=by
 apply node_keep h;intro k;apply m <;>rw [addr_nat _ _ _ hj k.isLt] <;>have hk:=k.isLt <;>omega
#print axioms Inputs.keep
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev Prev (s:MachineState)(d:Decoded)(r:Fin 12)(next:Array Nat):Prop:=
 ∀o<nOwners d r,∀j<2^(rowDepth r),r.val≠11→Inner.NodeMem s (TreeInputs.previous r (TreeInputs.childId o j)) (TreeInputs.get next (TreeInputs.childId o j))
abbrev Guards (s:MachineState)(d:Decoded)(r:Fin 12)(g:Array Nat):Prop:=
 ∀o<nOwners d r,∀j<2^(rowDepth r),guarded r=true→
  let i:=TreeInputs.guardId r o j
  TreeInputs.guardAt s (TreeInputs.guardAddr i) (TreeInputs.get g i) ∧ TreeInputs.get g i<cLimit
theorem guards_keep {s t:MachineState}{d:Decoded}{r:Fin 12}{g:Array Nat}(h:Guards s d r g)
 (mem:∀a:Word,0x610000≤a.toNat→a.toNat<0x628000→t.getMem a=s.getMem a):Guards t d r g:=by
 intro o ho j hj guardedR
 have R:=TreeLeafChild.owners d r;have J:=TreeLeafChild.indices r;have mult:=Nat.mul_le_mul_left o J
 let i:=TreeInputs.guardId r o j
 have bound:i<4096:=by dsimp [i,TreeInputs.guardId];omega
 have loc (k:Nat)(hk:k≤16):(TreeInputs.guardAddr i+w k).toNat=0x610000+24*i+k:=by
  change (w (0x610000+24*i)+w k).toNat=_
  rw [←BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
 have keep (k:Nat)(hk:k≤16):t.getMem (TreeInputs.guardAddr i+w k)=s.getMem (TreeInputs.guardAddr i+w k):=
  mem _ (by rw [loc k hk];omega) (by rw [loc k hk];omega)
 obtain ⟨⟨a,b,c⟩,bd⟩:=h o ho j hj guardedR
 have z:=keep 0 (by decide);rw [show TreeInputs.guardAddr i+w 0=TreeInputs.guardAddr i from BitVec.add_zero _] at z
 exact ⟨⟨z.trans a,(keep 8 (by decide)).trans b,(keep 16 (by decide)).trans c⟩,bd⟩
theorem child_small (r:Fin 12)(o j:Nat)(hj:j<2^rowDepth r):TreeInputs.childId o j<256:=by
 have:=TreeLeafChild.indices r;have:=Nat.mod_lt o (by decide:0<16);unfold TreeInputs.childId;omega
def bankAndGuard (s t:MachineState):Prop:=∀a:Word,0x610000≤a.toNat→a.toNat<0x683000→t.getMem a=s.getMem a
theorem tree_static {s t:MachineState}(f:MemEqOutside (TreeCall.writes 0) s t):bankAndGuard s t:=by
 intro a lo hi;apply f;intro z hz
 change z∈[(0xdffea0-5*432,0xdffea0),(0xdfff58,0xdfff70),(0x190000,0x190498)] at hz
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl|rfl <;>dsimp <;>omega
theorem prev_static {s t:MachineState}{r:Fin 12}{d:Decoded}{v:Array Nat}(h:Prev s d r v)
 (m:∀a:Word,0x680000≤a.toNat→a.toNat<0x683000→t.getMem a=s.getMem a):Prev t d r v:=by
 intro o ho j hj hn;exact bank_low_keeps (r.val+1) _ (child_small r o j hj) m _ (h o ho j hj hn)
theorem prev_write {s t:MachineState}{r:Fin 12}{d:Decoded}{v:Array Nat}(i:Nat)(hi:i<256)(h:Prev s d r v)
 (mem:MemEqOutside (writeWindow r.val i) s t):Prev t d r v:=by
 intro o ho j hj hn
 exact bank_write_keeps _ i (r.val+1) _ hi (child_small r o j hj) (Or.inl (by omega)) mem _ (h o ho j hj hn)
theorem guard_write {s t:MachineState}{r:Fin 12}{d:Decoded}{v:Array Nat}(i:Nat)(h:Guards s d r v)(mem:MemEqOutside (writeWindow r.val i) s t):Guards t d r v:=by
 apply guards_keep h;intro a _ up;apply mem;intro z hz;rcases List.mem_singleton.mp hz with rfl;left;dsimp;omega
theorem saved_write {s t:MachineState}{r:Fin 12}{v:Saved}(i:Nat)(h:SavedIf s v)(mem:MemEqOutside (writeWindow r.val i) s t):SavedIf t v:=by
 apply saved_if_keep h;intro j k;apply mem;intro z hz;rcases List.mem_singleton.mp hz with rfl;left
 have tab:∀(j:Fin 49)(k:Fin 3),(Inner.openAddr j.val+w (8*k.val)).toNat<0x680000:=by decide +kernel
 exact (tab j k).trans_le (by dsimp;omega)
theorem guard_static {s t:MachineState} (mem:MemEqOutside guardRanges s t):∀a:Word,0x680000≤a.toNat→a.toNat<0x683000→t.getMem a=s.getMem a:=by
 intro a lo hi;apply mem;intro z hz;simp only [guardRanges,List.mem_cons,List.not_mem_nil,or_false] at hz
 rcases hz with rfl|rfl|rfl <;>dsimp <;>omega
theorem saved_guard {s t:MachineState}{v:Saved}(h:SavedIf s v)(mem:MemEqOutside guardRanges s t):SavedIf t v:=by
 apply saved_if_keep h;intro j k;apply mem
 exact (show ∀(j:Fin 49)(k:Fin 3),∀z∈guardRanges,(Inner.openAddr j.val+w (8*k.val)).toNat<z.1 ∨ z.2≤(Inner.openAddr j.val+w (8*k.val)).toNat by decide +kernel) j k
#print axioms prev_write
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleSpec OracleComp
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
abbrev rowSteps (r:Fin 12)(d:Decoded):=setupSteps r + 200018*nOwners d r
abbrev rowCycles (r:Fin 12)(d:Decoded):=setupCycles r + 500018*nOwners d r
structure RowIn (s:MachineState)(sk:SecretKey)(d:Decoded)(r:Fin 12)(prev:Array Nat×Saved):Prop where
 pc:Match s (rowIn r)
 input:Inputs s sk d
 previous:Prev s d r prev.1
 saved:SavedIf s prev.2
 bound:CaptBound prev.2
structure RowOut (s t:MachineState)(sk:SecretKey)(d:Decoded)(r:Fin 12)(prev out:Array Nat×Saved)(c:ExecCost):Prop where
 pc:Match t (atEnd r)
 input:Inputs t sk d
 roots:∀j,j<nOwners d r→ rootMem t r.val j out.1
 saved:SavedIf t out.2
 rootBound:BoundArray out.1 cLimit
 bound:CaptBound out.2
 counts:∀slot,slotCount slot out.2=slotCount slot prev.2+rowTick r slot
 frame:Wide s t
 fee:SignerTop.Bill (layerFee d.route r) (rowCycles r d) c
def RowCall:Prop:=∀(sk:SecretKey)(raw:BitVec 256)(d:Decoded),decode raw=some d→∀(r:Fin 12)(prev:Array Nat×Saved)(s:MachineState),
 RowIn s sk d r prev → SimRun signImage s (signRow SignerTop.askM sk d prev r) (rowSteps r d)
 (fun t out c=>RowOut s t sk d r prev out c)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section

namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace AllRows

abbrev index (i:Nat):Fin 12:=⟨i%12,Nat.mod_lt _ (by decide)⟩
def plan : Nat → List (Fin 12)
 | 0 => []
 | n+1 => index n :: plan n

structure Finished (s:MachineState)(sk:SecretKey)(d:Decoded)(v:Array Nat×Saved):Prop where
 pc:s.pc=0x3410#64
 header:SignerTop.Header s
 input:Inputs s sk d
 roots:∀i,i<2^(3+d.route.toNat)→SignerTop.NodeMem s (SignerTop.bank i) false (SignerTop.valAt v.1 i)
 saved:SavedIf s v.2
 rootBound:BoundArray v.1 cLimit
 bound:CaptBound v.2

def State (s:MachineState)(sk:SecretKey)(d:Decoded)(v:Array Nat×Saved): Nat→Prop
 | 0 => Finished s sk d v
 | n+1 => RowIn s sk d (index n) v

private theorem next_index (n:Nat)(hn:n+1<12):((index n).val+1)=(index (n+1)).val:=by
 simp only [index,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (by omega:n<12)]

private theorem next_roots {a t:MachineState}{d:Decoded}{v:Array Nat}
 (n:Nat)(hn:n+1<12)(roots:∀i,i<nOwners d (index (n+1)) → rootMem a (index (n+1)).val i v)
 (mem:Unchanged a t):Prev t d (index n) v:=by
 intro o ho j hj _
 have indices:=next_index n hn
 have limit:TreeInputs.childId o j<nOwners d (index (n+1)):=by
   by_cases zero:n=0
   · subst n
     change o<2^(3+d.route.toNat) at ho
     change j<16 at hj
     change (o%16)*16+j<16*2^(3+d.route.toNat)
     have le:=Nat.mod_le o 16
     omega
   · have x:(index (n+1)).val≠0:=by change (n+1)%12≠0;rw [Nat.mod_eq_of_lt hn];omega
     have y:(index (n+1)).val≠1:=by change (n+1)%12≠1;rw [Nat.mod_eq_of_lt hn];omega
     simpa only [nOwners,if_neg x,if_neg y] using child_small (index n) o j hj
 have h:=roots _ limit
 change Inner.NodeMem t (bank ((index n).val+1) (TreeInputs.childId o j)) _
 rw [indices]
 exact node_keep h (fun k=>mem _)

theorem transition {s a t:MachineState}{sk:SecretKey}{d:Decoded}{prev out:Array Nat×Saved}{c:ExecCost}
 (n:Nat)(hn:n<12)(row:RowOut s a sk d (index n) prev out c)
 (m:Match t (nextRow (index n)))(mem:Unchanged a t):State t sk d out n:=by
 have input:=row.input.keep (no_writes mem rowRanges)
 have saved:=saved_if_keep row.saved (fun _ _=>mem _)
 cases n with
 |zero=>
   have fin:Match t ⟨0x3410,constants⟩:=m
   refine ⟨fin.pc,⟨fin.regs .x2 _ rfl,fin.regs .x19 _ rfl,fin.regs .x20 _ rfl⟩,input,?_,saved,row.rootBound,row.bound⟩
   intro i hi
   have h:=row.roots i hi
   exact ⟨(mem _).trans h.1,(mem _).trans h.2.1,(mem _).trans h.2.2⟩
 |succ n=>
   have ix: (index (n+1)).val=n+1:=Nat.mod_eq_of_lt hn
   have sign:(index (n+1)).val≠0:=by omega
   have next:nextRow (index (n+1))=rowIn (index n):=by
     simp only [nextRow,dif_neg sign]
     congr 1;apply Fin.ext
     change (n+1)%12-1=n%12;rw [Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt (by omega:n<12)];omega
   rw [next] at m
   exact ⟨m,input,next_roots n hn row.roots mem,saved,row.bound⟩

end AllRows
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section

namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleSpec OracleComp
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

namespace AllRows

abbrev count (ls:List (Fin 12))(slot:Nat):=(ls.map (fun r=>rowTick r slot)).sum
abbrev fee (ls:List (Fin 12))(b:Bool):=(ls.map (layerFee b)).sum
abbrev steps (ls:List (Fin 12))(b:Bool):=(ls.map (fun r=>setupSteps r+200018*owners b r+3)).sum
abbrev cycles (ls:List (Fin 12))(b:Bool):=(ls.map (fun r=>setupCycles r+500018*owners b r+3)).sum
structure FoldPost (n:Nat)(s:MachineState)(sk:SecretKey)(d:Decoded)(prev:Array Nat×Saved)
 (t:MachineState)(out:Array Nat×Saved)(c:ExecCost):Prop where
 finish:Finished t sk d out
 frame:Wide s t
 slots:∀i,slotCount i out.2=slotCount i prev.2+count (plan n) i
 bill:SignerTop.Bill (fee (plan n) d.route) (cycles (plan n) d.route) c

theorem single (row:RowCall)(sk:SecretKey)(raw:BitVec 256)(d:Decoded)(hit:decode raw=some d)
 (n:Nat)(hn:n<12)(prev:Array Nat×Saved)(s:MachineState)(ready:State s sk d prev (n+1)):
 SimRun signImage s (signRow SignerTop.askM sk d prev (index n)) (rowSteps (index n) d+3)
  (fun t out c=>State t sk d out n ∧ Wide s t ∧
   (∀slot,slotCount slot out.2=slotCount slot prev.2+rowTick (index n) slot) ∧
   SignerTop.Bill (layerFee d.route (index n)) (rowCycles (index n) d+3) c):=by
 have first:=row sk raw d hit (index n) prev s ready
 apply first.then_steps_var (M:=3)
 intro a out c done _
 obtain ⟨t,A,m,mem⟩:=advance_row a _ done.pc
 have bl:=done.fee.add (show SignerTop.Bill 0 3 ⟨3,3,0,0⟩ from ⟨le_rfl,le_rfl,rfl,rfl⟩)
 exact ⟨3,3,t,le_rfl,A,transition n hn done m mem,done.frame.trans (no_writes mem rowRanges),done.counts,
   by simpa only [Nat.add_zero] using bl⟩

theorem fold (row:RowCall)(sk:SecretKey)(raw:BitVec 256)(d:Decoded)(hit:decode raw=some d)
 (n:Nat) : ∀(prev:Array Nat×Saved)(s:MachineState),n≤12 → State s sk d prev n →
 SimRun signImage s ((plan n).foldlM (signRow SignerTop.askM sk d) prev) (steps (plan n) d.route)
   (FoldPost n s sk d prev):=by
 induction n with
 |zero=>
   intro prev s _ h
   apply (SimRun.of_steps_val prev (Steps.refl (image:=signImage) s)).conseq le_rfl
   rintro t out c ⟨rfl,rfl,rfl⟩ _
   exact ⟨h,no_writes (fun _=>rfl) rowRanges,fun i=>rfl,⟨le_rfl,le_rfl,rfl,rfl⟩⟩
 |succ n ih=>
   intro prev s hn h
   have A:=single row sk raw d hit n (by omega) prev s h
   have B:=A.bind (ideal₂:=fun a=>(plan n).foldlM (signRow SignerTop.askM sk d) a)
       (m₂:=steps (plan n) d.route) (P₂:=fun t v _ u out c=>FoldPost n t sk d v u out c)
       (fun t v _ post _=>ih v t (by omega) post.1)
   apply B.conseq le_rfl
   rintro u out c ⟨t,v,a,b,⟨_,m1,c1,b1⟩,_,rec,_,rfl⟩ _
   refine ⟨rec.finish,m1.trans rec.frame,?_,?_⟩
   · intro i
     rw [rec.slots i,c1 i]
     exact Nat.add_assoc _ _ _
   · exact b1.add rec.bill

end AllRows

theorem rows_of_row (row:RowCall):RowsCall:=by
 intro sk raw d hit s pc header decoded rom key
 obtain ⟨a,A,m,mem⟩:=begin_rows s pc header
 have input:Inputs s sk d:=⟨decoded,rom,key⟩
 have initial:AllRows.State a sk d (#[],[]) 12:=
   ⟨m,input.keep (no_writes mem rowRanges),fun _ _ _ _ h=>False.elim (h rfl),saved_if_nil a,by simp [CaptBound]⟩
 have run:=AllRows.fold row sk raw d hit 12 (#[],[]) a le_rfl initial
 have geom:∀b:Bool,7+AllRows.steps (AllRows.plan 12) b≤700000000 ∧ 7+AllRows.cycles (AllRows.plan 12) b≤1600000000:=by decide +kernel
 have plan:AllRows.plan 12=actualRows:=by decide +kernel
 change SimRun signImage s (actualRows.foldlM (signRow SignerTop.askM sk d) (#[],[])) 700000000 _
 rw [←plan]
 apply (SimRun.steps_then A run).conseq (geom d.route).1
 rintro t out c ⟨b,done,_,rfl⟩ _
 have cover (i:Fin 49):0<slotCount i.val out.2:=by
   rw [done.slots i.val,slotCount_nil,Nat.zero_add]
   change 0<((AllRows.plan 12).map (fun r=>rowTick r i.val)).sum
   rw [plan];change 0<((List.finRange 12).reverse.map (fun r=>rowTick r i.val)).sum
   rw [row_cover,if_pos i.isLt];decide
 refine ⟨done.finish.pc,done.finish.header,done.finish.input.fs,done.finish.roots,saved_actual done.finish.saved cover,
    done.finish.rootBound,fun i _=>bounded_read _ done.finish.bound i,(no_writes mem rowRanges).trans done.frame,?_,?_,?_,?_⟩
 · change 0+b.calls=totalCalls d.route
   simpa only [Nat.zero_add,AllRows.fee,plan,totalCalls] using done.bill.calls
 · change 0+b.blocks=totalCalls d.route
   simpa only [Nat.zero_add,AllRows.fee,plan,totalCalls] using done.bill.blocks
 · change 7+b.cycles≤1600000000
   exact (Nat.add_le_add_left done.bill.bound 7).trans (geom d.route).2
 · change 7+b.steps≤7+b.cycles
   exact Nat.add_le_add_left done.bill.order 7

#print axioms rows_of_row
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleSpec OracleComp
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
abbrev Acc:=Array Nat×Saved
structure Inventory (sk:SecretKey)(d:Decoded)(r:Fin 12)(prior:Acc)(guard:Array Nat)(i:Nat)(s:MachineState)(a:Acc):Prop where
 pc:Match s (afterOwner r d.route i)
 input:Inputs s sk d
 previous:Prev s d r prior.1
 tape:Guards s d r guard
 roots:∀j,j < i→ rootMem s r.val j a.1
 saved:SavedIf s a.2
 size:a.1.size=i
 rb:BoundArray a.1 cLimit
 cb:CaptBound a.2
 counts:∀slot,slotCount slot a.2=slotCount slot prior.2+(if ownerAt d r < i then rowTick r slot else 0)
abbrev ownerCost (d:Decoded)(r:Fin 12):=treeFee d.route r.val (rowDepth r)
def ownerStep (d:Decoded)(r:Fin 12)(v g:Array Nat)(a:Acc)(i:Nat):OracleComp HashSpec Acc:=do
 let o←treeM SignerTop.askM d r i v g (rowDepth r) 0
 return (a.1.push o.1,o.2++a.2)
theorem init_inventory {s t:MachineState}{sk:SecretKey}{d:Decoded}{r:Fin 12}{v:Acc}{g:Array Nat}{c:ExecCost}
 (h:RowIn s sk d r v)(pr:Prepared s t d r g c):Inventory sk d r v g 0 t (#[],v.2):=by
 have nz:0<owners d.route r:=(show ∀b:Bool,∀r:Fin 12,0<owners b r by decide +kernel) d.route r
 exact ⟨by simpa only [afterOwner,if_neg (Nat.ne_of_lt nz)] using pr.entry,
  h.input.keep (guard_wide pr.frame),prev_static h.previous (guard_static pr.frame),pr.guard,
  fun _ hj=>False.elim (Nat.not_lt_zero _ hj),saved_guard h.saved pr.frame,rfl,bound_empty _ (by decide),h.bound,
  fun slot=>by simp⟩
theorem tree_inputs {sk:SecretKey}{d:Decoded}{r:Fin 12}{v:Acc}{g:Array Nat}{i:Nat}{s t:MachineState}{a:Acc}
 (inv:Inventory sk d r v g i s a)(mem:Unchanged s t):TreeInputs.Input t d r v.1 g:=by
 have I:=inv.input.keep (no_writes mem rowRanges)
 have R:=guards_keep inv.tape (fun q _ _=>mem q)
 exact ⟨TreeTable.material I.fs I.ro,prev_static inv.previous (fun q _ _=>mem q),
  fun o ho j hj guardedR=>(R o ho j hj guardedR).1,fun o ho j hj guardedR=>(R o ho j hj guardedR).2⟩
theorem advance_inventory {sk:SecretKey}{d:Decoded}{r:Fin 12}{v:Acc}{g:Array Nat}{i:Nat}{s y z t:MachineState}{a:Acc}{out:Nat×Saved}{c:ExecCost}
 (hi:i<nOwners d r)(leaf:d.leaves r<2^rowDepth r)(inv:Inventory sk d r v g i s a)
 (unch:Unchanged s y)(ret:TreeCall.Output 0 d r i (rowDepth r) 0 y z out c)
 (p:Match t (afterOwner r d.route (i+1)))(node:Inner.NodeMem t (bank r.val i) out.1)
 (store:MemEqOutside (writeWindow r.val i) z t):
 Inventory sk d r v g (i+1) t (a.1.push out.1,out.2++a.2) ∧ Wide s t:=by
 have small:i<256:=Nat.lt_of_lt_of_le hi (TreeLeafChild.owners d r)
 have wide:Wide s t:=((no_writes unch rowRanges).trans (tree_wide ret.frame)).trans (write_wide r.val i small store)
 have old:bankAndGuard s z:=fun q l h=>(tree_static ret.frame q l h).trans (unch q)
 have bankSame (q:Word)(l:0x680000≤q.toNat)(h:q.toNat<0x683000):z.getMem q=s.getMem q:=old q (by omega) h
 have A:=prev_static inv.previous bankSame
 have G:=guards_keep inv.tape (fun q l h=>old q l (by omega))
 have pre:=saved_if_keep inv.saved (fun j k=>unch _)
 refine ⟨⟨p,inv.input.keep wide,prev_write i small A store,guard_write i G store,?_,
   saved_write i (saved_if_advance pre ret.captures) store,by simpa only [Array.size_push,inv.size],
   bound_push _ _ _ inv.rb ret.bounded.1,bound_append _ _ ret.bounded.2 inv.cb,?_⟩,wide⟩
 · intro j hj
   by_cases eq:j=i
   · subst j
     have read:TreeInputs.get (a.1.push out.1) i=out.1:=by unfold TreeInputs.get;rw [Array.getElem?_push,if_pos inv.size.symm];rfl
     exact (show Inner.NodeMem t (bank r.val i) (TreeInputs.get (a.1.push out.1) i) from read.symm ▸ node)
   · have less:j < i:=by omega
     have read:TreeInputs.get (a.1.push out.1) j=TreeInputs.get a.1 j:=by simp [TreeInputs.get,Array.getElem?_push,inv.size,eq]
     change Inner.NodeMem t (bank r.val j) (TreeInputs.get (a.1.push out.1) j)
     rw [read]
     exact bank_write_keeps _ i _ j small (by omega) (Or.inr (Ne.symm eq)) store _ (bank_low_keeps _ _ (by omega) bankSame _ (inv.roots j less))
 · intro slot
   rw [slotCount_append,count_after_tree ret leaf,inv.counts]
   split <;>split <;>split <;>omega
#print axioms advance_inventory
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleSpec OracleComp
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
theorem single (tree:TreeCall.TopCall)(sk:SecretKey)(raw:BitVec 256)(d:Decoded)(hit:decode raw=some d)(r:Fin 12)
 (v:Acc)(g:Array Nat)(i:Nat)(hi:i<nOwners d r)(s:MachineState)(a:Acc)(inv:Inventory sk d r v g i s a):
 SimRun signImage s (ownerStep d r v.1 g a i) 200018
  (fun t ans c=>Inventory sk d r v g (i+1) t ans ∧ Wide s t ∧ SignerTop.Bill (ownerCost d r) 500018 c):=by
 have ip:Match s (ownerIn r d.route i):=by
   have ne:i≠owners d.route r:=Nat.ne_of_lt hi
   simpa only [afterOwner,if_neg ne] using inv.pc
 obtain ⟨y,step,args,control,prev⟩:=prepare_tree s r d.route i ip
 have call:=tree raw d hit r i hi v.1 g y (tree_inputs inv prev) args.pc args.stack args.ret args.dst args.row args.owner args.height args.idx
 let join:Nat×Saved→Acc:=fun out=>(a.1.push out.1,out.2++a.2)
 have callBack:=call.then_steps_var (M:=11) (Q:=fun t out c=>
      Inventory sk d r v g (i+1) t (join out) ∧ Wide s t ∧ SignerTop.Bill (ownerCost d r) 500011 c) (by
   intro z out c ret _
   have keep:Protects y z:=protects_of_call (ret.sp.trans args.stack.symm) ret.preserved
   have held:=owner_hold_kept y z r d.route i keep control
   obtain ⟨t,k,bnd,after,ctl,node,frame⟩:=store_owner z ret.pc r d.route i hi out.1 held ret.node
   obtain ⟨upd,wide⟩:=advance_inventory hi ((decoded_limits raw d hit).2.1 r) inv prev ret ctl node frame
   refine ⟨k,k,t,bnd,after,upd,wide,?_⟩
   exact ⟨by change c.steps+k≤c.cycles+k;have:=ret.steps;omega,
     by change c.cycles+k≤500011;have:=ret.cycles;omega,
     by simpa only [ExecCost.add,Nat.add_zero] using ret.calls,
     by simpa only [ExecCost.add,Nat.add_zero] using ret.blocks⟩)
 have all:=SimRun.steps_then step (SimRun.map join callBack)
 have eq:ownerStep d r v.1 g a i=join <$> treeM SignerTop.askM d r i v.1 g (rowDepth r) 0:=by
   rw [map_eq_bind_pure_comp];rfl
 rw [eq];apply all.conseq le_rfl
 rintro t ans fee ⟨c,⟨out,⟨st,frame,cost⟩,rfl⟩,_,rfl⟩ _
 exact ⟨st,frame,by simpa only [Nat.zero_add] using (show SignerTop.Bill 0 7 ⟨7,7,0,0⟩ from ⟨le_rfl,le_rfl,rfl,rfl⟩).add cost⟩
#print axioms single
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleSpec OracleComp
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
def foldProgram (d:Decoded)(r:Fin 12)(prior:Acc)(g:Array Nat)(k:Nat):OracleComp HashSpec Acc:=
 (List.range k).foldlM (ownerStep d r prior.1 g) (#[],prior.2)
theorem unfold_fold (d:Decoded)(r:Fin 12)(v:Acc)(g:Array Nat)(k:Nat):
 foldProgram d r v g (k+1)=foldProgram d r v g k >>= fun a=>ownerStep d r v.1 g a k:=by
 simp [foldProgram,List.range_succ,List.foldlM_append]
theorem owners_run (tree:TreeCall.TopCall)(sk:SecretKey)(raw:BitVec 256)(d:Decoded)(hit:decode raw=some d)(r:Fin 12)
 (v:Acc)(g:Array Nat)(s:MachineState)(start:Inventory sk d r v g 0 s (#[],v.2))(k:Nat)(hk:k≤nOwners d r):
 SimRun signImage s (foldProgram d r v g k) (200018*k)
  (fun t ans c=>Inventory sk d r v g k t ans ∧ Wide s t ∧ SignerTop.Bill (k*ownerCost d r) (500018*k) c):=by
 induction k with
 |zero=>
   apply (SimRun.of_steps_val ((#[],v.2):Acc) (Steps.refl (image:=signImage) s)).conseq (by decide)
   rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
   exact ⟨start,MemEqOutside.refl _ _,by constructor <;>simp⟩
 |succ k ih=>
   rw [unfold_fold]
   have left:=ih (by omega)
   have join:=left.bind (P₂:=fun t _ _ u a c=>Inventory sk d r v g (k+1) u a ∧ Wide t u ∧ SignerTop.Bill (ownerCost d r) 500018 c)
     (fun t a _ pr _=>single tree sk raw d hit r v g k (by omega) t a pr.1)
   apply join.conseq (by omega)
   rintro _ _ _ ⟨_,_,_,_,⟨_,f1,c1⟩,_,⟨done,f2,c2⟩,_,rfl⟩ _
   exact ⟨done,f1.trans f2,by rw [Nat.succ_mul k (ownerCost d r),Nat.mul_succ 500018 k];exact c1.add c2⟩
#print axioms owners_run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleSpec OracleComp
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
theorem runRow (tree:TreeCall.TopCall)(guard:GuardCall):RowCall:=by
 intro sk raw d hit r prev s pr
 have start:=prepare guard sk d r s pr.pc pr.input.fs pr.input.ro pr.input.key
 have eq:signRow SignerTop.askM sk d prev r=guardTape SignerTop.askM sk d r >>= fun g=>foldProgram d r prev g (nOwners d r):=rfl
 rw [eq]
 have join:=start.bind (P₂:=fun t g _ u ans c=>Inventory sk d r prev g (nOwners d r) u ans ∧ Wide t u ∧
   SignerTop.Bill (nOwners d r*ownerCost d r) (500018*nOwners d r) c)
   (fun t g c h _=>owners_run tree sk raw d hit r prev g t (init_inventory pr h) _ le_rfl)
 apply join.conseq le_rfl
 rintro t result c ⟨u,g,c1,c2,h,_,⟨done,fr,fee⟩,_,rfl⟩ _
 have bounds:=decoded_limits raw d hit
 have atBound:=owner_path d bounds.1 bounds.2.1 r
 have setup:SignerTop.Bill (privateFee r.val) (setupCycles r) c1:=⟨h.order,h.cycles,h.calls,h.blocks⟩
 have price:privateFee r.val+nOwners d r*ownerCost d r=layerFee d.route r:=by rw [owner_count];rfl
 have den:=setup.add fee
 rw [price] at den
 exact ⟨by simpa only [afterOwner,show nOwners d r=owners d.route r by rfl,if_pos rfl,if_true] using done.pc,
  done.input,done.roots,done.saved,done.rb,done.cb,fun slot=>by simpa only [if_pos atBound] using done.counts slot,
  (guard_wide h.frame).trans fr,den⟩
#print axioms runRow
end ShrincsGolfCandidate.Caps2833.Forest.Physical.SignerRows
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardSelect
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
open TreeInputs TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private theorem mask (pointer x y:Word):
    ((BinOp.eval .sltu pointer 1#64+0xffffffffffffffff#64) &&&
       ((BinOp.eval .sltu 0#64 (x ^^^ y)+0xffffffffffffffff#64) &&& pointer))=
      if x=y then pointer else 0#64:=by
  have small:(pointer.ult 1#64=true) ↔ pointer=0#64:=by
    rw [BitVec.ult_iff_toNat_lt]
    change pointer.toNat<1 ↔ pointer=0#64
    constructor
    · intro h;apply BitVec.eq_of_toNat_eq;change pointer.toNat=0;omega
    · rintro rfl;decide
  have diff:((0#64).ult (x ^^^ y)=true) ↔ x≠y:=by
    rw [BitVec.ult_iff_toNat_lt]
    change 0<(x ^^^ y).toNat ↔ x≠y
    constructor
    · intro h eq;subst y;simp at h
    · intro h
      by_contra ng
      have z:(x ^^^ y)=0#64:=by apply BitVec.eq_of_toNat_eq;change (x ^^^ y).toNat=0;omega
      exact h (BitVec.xor_eq_zero_iff.mp z)
  simp only [BinOp.eval,small,diff]
  by_cases zero:pointer=0#64 <;>by_cases same:x=y <;>simp [zero,same]
  all_goals first | rfl | exact BitVec.allOnes_and | simp only [show 0xffffffffffffffff#64=BitVec.allOnes 64 by rfl,BitVec.allOnes_and]

private theorem subtract (c d:Fin 17)(le:d.val≤c.val):
    let n:=(BinOp.eval (.w .sub) (w c.val) (w d.val) <<< (32:Nat)) >>> (32:Nat)
    n=w (c.val-d.val) ∧ n-w c.val=0#64-w d.val:=by decide +revert +kernel

abbrev changes:List Reg:=[.x5,.x8,.x9,.x10,.x11,.x12,.x17,.x18,.x30,.x31]

structure ResultAt(s t:MachineState)(r:Fin 12)(o j lf cap digit:Nat)(slot:Word):Prop where
 pc:t.pc=0x3c44#64
 selected:t.getReg .x17=(if lf=j then slot else 0#64)
 remaining:t.getReg .x30=w (cap-digit)
 adjust:t.getReg .x8=0#64-w digit
 tag:t.getReg .x31=w (4+256*r.val+4096*o+j*2^20)
 radix:t.getReg .x9=36079#64
 shift:t.getReg .x18=0x1000000#64
 regs:RegsPreserved changes s t
 mem:∀a,t.getMem a=s.getMem a

theorem run (s:MachineState)(r:Fin 12)(o j lf cap digit:Nat)(slot:Word)
    (pc:s.pc=0x3b7c#64)(rawSlot:s.getReg .x12=slot)(leaf:s.getReg .x17=w lf)(ix:s.getReg .x14=w j)
    (ch:s.getReg .x8=w cap)(dg:s.getReg .x6=w digit)(scaled:s.getReg .x16=w (j*2^20))
    (ow:s.getReg .x11=w (4096*o))(row:s.getReg .x10=w (256*r.val))
    (live:0<cap)(max:cap≤16)(fits:digit≤cap)(lfSmall:lf<256)(ixSmall:j<16):
    ∃t,Steps signImage s 19 19 t ∧ ResultAt s t r o j lf cap digit slot:=by
  let a:=b3b7c s
  let b:=b3b98 a
  let t:=b3b9c b
  have A:=b3b7c_steps s pc (by trivial)
  have B:=b3b98_steps a (by rfl) (by trivial)
  have active:(w cap == 0#64)=false:=by
    obtain ⟨k,hk⟩:∃k:Fin 17,k.val=cap:=⟨⟨cap,by omega⟩,rfl⟩
    rw [←hk] at live ⊢
    exact (by decide +kernel : ∀u:Fin 17,0<u.val→(w u.val == 0#64)=false) k live
  have C:=b3b9c_steps b (by change (if s.getReg .x8 == 0#64 then _ else _)=_;rw [ch,active];rfl) (by trivial)
  have selec:a.getReg .x17=(if lf=j then slot else 0#64):=by
    change ((BinOp.eval .sltu (s.getReg .x12) 1#64+0xffffffffffffffff#64) &&&
      ((BinOp.eval .sltu 0#64 (s.getReg .x17 ^^^ s.getReg .x14)+0xffffffffffffffff#64) &&& s.getReg .x12))=_
    rw [rawSlot,leaf,ix,mask]
    have equiv:w lf=w j ↔ lf=j:=by
      constructor
      · intro same
        have h:=congrArg BitVec.toNat same
        simp only [w,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : lf<2^64),Nat.mod_eq_of_lt (by omega : j<2^64)] at h
        exact h
      · exact congrArg _
    simp only [equiv]
  have remain:=subtract ⟨cap,by omega⟩ ⟨digit,by omega⟩ fits
  have remreg:t.getReg .x30=w (cap-digit):=by
    change ((BinOp.eval (.w .sub) (s.getReg .x8) (s.getReg .x6) <<< (32:Nat)) >>> (32:Nat))=_
    rw [ch,dg];exact remain.1
  have adjustment:t.getReg .x8=0#64-w digit:=by
    change ((BinOp.eval (.w .sub) (s.getReg .x8) (s.getReg .x6) <<< (32:Nat)) >>> (32:Nat))-s.getReg .x8=_
    rw [ch,dg];exact remain.2
  have tagreg:t.getReg .x31=w (4+256*r.val+4096*o+j*2^20):=by
    change (s.getReg .x16+s.getReg .x11+s.getReg .x10)+w 4=_
    rw [scaled,ow,row]
    simp only [w,←BitVec.ofNat_add]
    apply congrArg;omega
  have kA:RegsPreserved changes s a:=SymState.regsPreserved (st:=b3b7cSym.res.st) (by decide) s _
  have kB:RegsPreserved changes a b:=SymState.regsPreserved (st:=b3b98Sym.res.st) (by decide) a _
  have kC:RegsPreserved changes b t:=SymState.regsPreserved (st:=b3b9cSym.res.st) (by decide) b _
  exact ⟨t,(A.trans B).trans C,⟨rfl,selec,remreg,adjustment,tagreg,rfl,rfl,
    fun q h=>(kC q h).trans ((kB q h).trans (kA q h)),fun _=>rfl⟩⟩

theorem capture_slot {s t:MachineState}{d:Decoded}{r:Fin 12}{o j cap digit:Nat}{slot:Word}
    (h:ResultAt s t r o j (d.leaves r) cap digit (if o=ownerAt d r then slot else 0#64)):
    t.getReg .x17=(if o=ownerAt d r ∧ j=d.leaves r then slot else 0#64):=by
  rw [h.selected]
  by_cases owner:o=ownerAt d r <;>by_cases leaf:j=d.leaves r <;>simp [owner,leaf,eq_comm] at *
#print axioms capture_slot
#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeGuardSelect
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeLeafChild
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv F5_2871.Machine.Base
open TreeInputs TreeBlocks.Block
set_option autoImplicit false
set_option maxHeartbeats 650000

abbrev childValue(r:Fin 12)(next:Array Nat)(o j:Nat):=if r.val=11 then 0 else get next (childId o j)
def End(s t:MachineState)(r:Fin 12)(j child:Nat):Prop:=
 Observed t child ∧ (∀a,t.getMem a=s.getMem a) ∧
 if guarded r then t.pc=0x3b20#64 ∧ RegsPreserved looseRegs s t
 else t.pc=0x3c88#64 ∧ RegsPreserved plainRegs s t ∧ t.getReg .x7=0 ∧ t.getReg .x29=0 ∧
        t.getReg .x28=0 ∧ t.getReg .x16=w (j*2^20)

private theorem shiftIndex(j:Fin 16):((w j.val <<< 32) >>> 12)=w (j.val*2^20):=by decide +revert +kernel

theorem run {s:MachineState}{d:Decoded}{r:Fin 12}{next guards:Array Nat}(table:TreeInputs.Input s d r next guards)
    (o j:Nat)(ownerLive:o<nOwners d r)(indexLive:j<2^rowDepth r)(pc:s.pc=0x3ab4#64)
    (row:s.getReg .x31=w r.val)(index:s.getReg .x14=w j)
    (owner:s.getMem (s.getReg .x2+88#64)=w o)(valid:accessValid (s.getReg .x2+88#64) 8=true):
    ∃ t n c,Steps signImage s n c t ∧ n≤28 ∧ c≤31 ∧ End s t r j (childValue r next o j):=by
  let a:=b3ab4 s
  have A:=b3ab4_steps s pc (by trivial)
  have keep:RegsPreserved looseRegs s a:=SymState.regsPreserved (st:=b3ab4Sym.res.st) (by decide) s _
  by_cases last:r.val=11
  · have pc':a.pc=0x3abc#64:=by change (if s.getReg .x31 != 11#64 then _ else _)=_;rw [row,last];rfl
    have B:=b3abc_steps a pc' (by trivial)
    have keep':RegsPreserved looseRegs a (b3abc a):=SymState.regsPreserved (st:=b3abcSym.res.st) (by decide) a _
    refine ⟨_,_,_,A.trans B,by decide,by decide,?_,fun _=>rfl,?_⟩
    · simp only [childValue,if_pos last,Observed];exact ⟨rfl,rfl,rfl⟩
    · simp only [guarded,last,or_true,decide_true,if_true]
      exact ⟨rfl,fun q h=>(keep' q h).trans (keep q h)⟩
  · have pc':a.pc=0x3acc#64:=by
      change (if s.getReg .x31 != 11#64 then _ else _)=_;rw [row];simp only [E.eval];revert last;fin_cases r <;>decide
    have slim:=indexLive.trans_le (indices r)
    let z:=b3b0c (b3af0 (b3acc a))
    obtain ⟨B,branch,child,regs,mem⟩:=fetch a r o j (get next (childId o j)) pc'
         row index owner (ownerLive.trans_le (owners d r)) slim valid (table.prev o ownerLive j indexLive last)
    have earlier:RegsPreserved looseRegs s z:=fun q h=>(regs q h).trans (keep q h)
    have value:childValue r next o j=get next (childId o j):=if_neg last
    by_cases gate:r.val=5
    · refine ⟨z,_,_,A.trans B,by decide,by decide,?_,mem,?_⟩
      · rw [value];exact child
      · simp only [guarded,gate,true_or,decide_true,if_true] at *
        exact ⟨branch,earlier⟩
    · have C:=b3c74_steps z (by simpa only [if_neg gate] using branch) (by trivial)
      have endReg:RegsPreserved [.x7,.x10,.x16,.x28,.x29] z (b3c74 z):=SymState.regsPreserved (st:=b3c74Sym.res.st) (by decide) z _
      have finalReg:RegsPreserved plainRegs s (b3c74 z):=earlier.trans endReg
        (by intro q;cases q <;>decide) (by intro q;cases q <;>decide)
      have jreg:z.getReg .x14=w j:=(earlier _ (by decide)).trans index
      have tag:(b3c74 z).getReg .x16=w (j*2^20):=by
        change ((z.getReg .x14 <<< 32) >>> 12)=_;rw [jreg];exact shiftIndex ⟨j,slim⟩
      refine ⟨_,_,_,(A.trans B).trans C,by decide,by decide,?_,mem,?_⟩
      · rw [value];exact child
      · simp only [guarded,gate,last,or_self,decide_false,if_false]
        exact ⟨rfl,finalReg,rfl,rfl,rfl,tag⟩

#print axioms run
end ShrincsGolfCandidate.Caps2833.Forest.Physical.TreeLeafChild
end
