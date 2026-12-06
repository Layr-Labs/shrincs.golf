import ShrincsGolfCandidate.Caps2833.Signer.DigestInput
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerDigitStore
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafArgs
import ShrincsGolfCandidate.Caps2833.Signer.KGLayerLeafReturn

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafBegin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private def affected : List Reg := [.x5,.x10,.x29]

theorem unchanged (s:MachineState) (r:Bool) (k:Fin 4) (q:Reg) (h:q ∉ affected) :
    (picked s r k).getReg q=s.getReg q := by
  have one(u:MachineState) : (b16f8 u).getReg q=u.getReg q :=
    SymState.regsPreserved (st:=b16f8Sym.res.st) (by decide +kernel) u _ q h
  have two(u:MachineState) : (b170c u).getReg q=u.getReg q :=
    SymState.regsPreserved (st:=b170cSym.res.st) (by decide +kernel) u _ q h
  have three(u:MachineState) : (b1720 u).getReg q=u.getReg q :=
    SymState.regsPreserved (st:=b1720Sym.res.st) (by decide +kernel) u _ q h
  have four(u:MachineState) : (b1728 u).getReg q=u.getReg q :=
    SymState.regsPreserved (st:=b1728Sym.res.st) (by decide +kernel) u _ q h
  by_cases z:branch r k=true
  · rw [picked,if_pos z];exact (four _).trans ((two _).trans (one _))
  · rw [picked,if_neg z];exact (three _).trans ((two _).trans (one _))

theorem private_ready (s:MachineState) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (a:Inputs s r k) (p:s.getReg .x17=0#64) (lfv:s.getReg .x13=.ofNat 64 lf)
    (tr:s.getReg .x14=.ofNat 64 tree) (si:s.getReg .x15=sel) (different:sel≠.ofNat 64 lf)
    (factor:s.getReg .x7=22193#64) (head:s.getReg .x8=.ofNat 64 (256*k.val+4096*lf)) :
    Private.Static (ready s r k) k.val lf tree (Pool.base r k lf) (params r k.val).len (capSrc r k) ∧
    (ready s r k).getReg .x30=0#64 :=by
  let t:=picked s r k
  have keep(q:Reg)(h:q∉affected):t.getReg q=s.getReg q:=unchanged s r k q h
  have sp:t.getReg .x2=Chain.sp:=(keep _ (by decide)).trans a.stack
  have leafAt:t.getReg .x13=.ofNat 64 lf:=(keep _ (by decide)).trans lfv
  have selection:t.getReg .x15=sel:=(keep _ (by decide)).trans si
  have atHead:t.getReg .x8=.ofNat 64 (256*k.val+4096*lf):=(keep _ (by decide)).trans head
  have off:(b1764 (b1734 t)).getReg .x8=.ofNat 64 (24+256*k.val+4096*lf):=by
    change t.getReg .x8+BitVec.ofNat 64 24=_
    rw [atHead,←BitVec.ofNat_add];apply congrArg (BitVec.ofNat 64);omega
  have endsp:(b1764 (b1734 t)).getReg .x31=Chain.sp+480#64:=congrArg (·+480#64) sp
  have output:(b1764 (b1734 t)).getReg .x23=DigitStore.src:=congrArg (·+32#64) sp
  refine ⟨⟨sp,endsp,?_,rfl,(keep _ (by decide)).trans factor,rfl,off,(keep _ (by decide)).trans tr,
    leaf_pool s r k lf a lfv,rfl,rfl,(keep _ (by decide)).trans p,output,(keep _ (by decide)).trans a.length,
    src t r k ((keep _ (by decide)).trans a.route) ((keep _ (by decide)).trans a.layerId)⟩,rfl⟩
  simpa only [if_neg different] using capture_mark t _ _ leafAt selection

#check private_ready
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafBegin
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
abbrev bodyEntry (s:MachineState) (r:Bool) (k:Fin 4) := LeafBegin.ready (LeafPrologue.lengthState s) r k
structure Opened (s t:MachineState) (r:Bool) (k:Fin 4) (lf tree:Nat) : Prop where
  pc : t.pc=0x17e8#64
  zero : t.getReg .x30=0#64
  static : Private.Static t k.val lf tree (Pool.base r k lf) (params r k.val).len (LeafBegin.capSrc r k)
  initialPart : LeafPrefix.State t [] (params r k.val).len k.val lf tree
  output : t.getReg .x6=LeafHash.result
  ra : t.getReg .x1=s.getReg .x1
  saved : LeafHash.Saved s t
  mem (x:Word) (hx:LeafInitialize.away x) : t.getMem x=s.getMem x

private theorem quiet (s:MachineState) (r:Bool) (k:Fin 4) :
    (LeafBegin.ready s r k).getReg .x1=s.getReg .x1 ∧ (LeafBegin.ready s r k).getReg .x6=s.getReg .x6 :=by
  constructor
  · exact LeafBegin.unchanged s r k .x1 (by decide)
  · exact LeafBegin.unchanged s r k .x6 (by decide)

theorem private_open (s:MachineState) (pc:s.pc=0x1670#64) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (env:Arguments s r k lf tree sel) (small:lf<2^20) (different:sel≠.ofNat 64 lf)
    (rom:(s.getWord32 (LeafPrologue.lenSlot r k)).toNat=(params r k.val).len) :
    let n:=34+(if LeafBegin.branch r k then 38 else 37)
    let c:=34+(if LeafBegin.branch r k then 47 else 46)
    Steps keygenImage s n c (bodyEntry s r k) ∧ Opened s (bodyEntry s r k) r k lf tree :=by
  let a:=LeafPrologue.lengthState s
  obtain ⟨envSteps,atPC,facts,link⟩:=enter s pc r k lf tree sel env small rom
  obtain ⟨steps,atBody⟩:=LeafBegin.steps a atPC r k facts.toInputs
  obtain ⟨vars,zero⟩:=LeafBegin.private_ready a r k lf tree sel facts.toInputs facts.privateMode facts.leaf facts.treeId
    facts.selection different facts.factor facts.header
  have initialPart:=LeafInitialize.empty a r k lf tree facts.stack facts.header facts.treeId (LeafInitialize.zeros s env.stack)
  have no:=quiet a r k
  exact ⟨envSteps.trans steps,atBody,zero,vars,initialPart,no.2.trans facts.output,no.1.trans link,
    LeafInitialize.ready_saves s r k env.stack,LeafInitialize.ready_memory s r k env.stack⟩

#check private_open
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block OracleComp OracleSpec Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure LeafDone (s t:MachineState) (l lf tree origin len:Nat) (p:Word)
    (xs:List Nat) (ys:List ChainResult) (n:Nat) (fee:ExecCost) : Prop where
  endAt : t.pc=0x1904#64
  control : Static t l lf tree origin len p
  full : LeafPrefix.State t (xs++ys.map ChainResult.last) len l lf tree
  leaves : ys.length=n
  regs (r:Reg)(h:r ∉ .x30::registerChanges): t.getReg r=s.getReg r
  mem (a:Word)(h:Cold a): t.getMem a=s.getMem a
  time : fee.cycles≤12000*n

theorem batch_run (s:MachineState) (l lf tree origin len:Nat) (capBase:Word) (lim seed:Nat→Nat)
    (st:Static s l lf tree origin len capBase) (data:Material s origin len capBase lim seed)
    (xs:List Nat) (k n:Nat) (ix:xs.length=k) (total:k+n=len)
    (pc:s.pc=if n=0 then 0x1904#64 else 0x17e8#64) (reg:s.getReg .x30=.ofNat 64 k)
    (initialPart:LeafPrefix.State s xs len l lf tree) :
    SimRun keygenImage s (batch (fun j=>chainProgram l tree lf j (lim j) 0 (seed j)) n k)
      (1900*n) (fun t ys fee=>LeafDone s t l lf tree origin len capBase xs ys n fee) := by
  induction n generalizing s xs k with
  | zero=>
    rw [batch]
    apply (SimRun.of_steps_val ([]:List ChainResult) (Steps.refl (image:=keygenImage) s)).conseq (by decide)
    rintro u ys z ⟨rfl,rfl,rfl⟩ _
    exact ⟨pc,st,by simpa using initialPart,rfl,fun _ _=>rfl,fun _ _=>rfl,by decide⟩
  | succ n ih=>
    have limN:=initialPart.bounds.2
    let j:Fin 23:=⟨k,by omega⟩
    let ptr:Fin 23552:=⟨origin+k,by have :=data.room;omega⟩
    have act:k<len:=by omega
    have ctr:Work s l lf tree k:=⟨st.stack,st.last,st.noCapture,st.radix,st.factor,st.stride,st.head,st.treeWord,reg⟩
    have address:=actualCap k capBase reg st.caps
    have src:SeedLoad.Source s ptr:=⟨st.privateMode,st.base,st.shift,by rw [st.seedOrigin,reg,←BitVec.ofNat_add],by rw [address];exact (data.span k act).1⟩
    have ca:(s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 (lim k):=by rw [address];exact data.word k act
    have small:=data.widths k act
    have first:=one s (by simpa using pc) ptr l lf tree j (lim k) (seed k) len ctr src ca small.1 small.2
      (data.valid k act) (data.pool k act) st.out st.lenReg xs initialPart ix act
    let cont (v:ChainResult) : OracleComp HashSpec (List ChainResult) := do
      let tail ← batch (fun j=>chainProgram l tree lf j (lim j) 0 (seed j)) n (k+1)
      pure (v::tail)
    have comb:=first.bind (m₂:=1900*n) (ideal₂:=cont)
      (P₂:=fun t v _ u ys fee=>∃tail,ys=v::tail ∧ LeafDone t u l lf tree origin len capBase (xs++[v.last]) tail n fee)
      (fun t v z h _=>by
        obtain ⟨atPC,index,prefixT,_,regs,wrote,_⟩:=h
        have keep(a:Word)(q:Cold a):t.getMem a=s.getMem a:=wrote a (cold a j q).1 (cold a j q).2
        have cond:(j.val+1=len) ↔ n=0:=by dsimp[j];omega
        have loc:t.pc=(if n=0 then 0x1904#64 else 0x17e8#64):=by
          by_cases done:n=0
          · simpa only [if_pos done,if_pos (cond.mpr done)] using atPC
          · simpa only [if_neg done,if_neg (fun eq=>done (cond.mp eq))] using atPC
        have rest:=ih t (st.keep regs) (data.keep keep) (xs++[v.last]) (k+1) (by simp [ix]) (by omega) loc index prefixT
        have mapped:=rest.map (v::·)
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ys z ⟨t,pr,rfl⟩ _;exact ⟨t,rfl,pr⟩)
    rw [batch]
    apply comb.conseq (by omega)
    rintro t ys z ⟨u,v,c1,c2,⟨_,_,_,_,regs,wrote,rfl⟩,_,⟨tail,rfl,h⟩,_,rfl⟩ _
    refine ⟨h.endAt,h.control,?_,by simp [h.leaves],fun r nr=>(h.regs r nr).trans (regs r nr),?_,?_⟩
    · simpa only [List.map_cons,List.append_assoc,List.singleton_append] using h.full
    · intro a q;exact (h.mem a q).trans (wrote a (cold a j q).1 (cold a j q).2)
    · have tailBill:=h.time;change 62+167*lim k+c2.cycles≤12000*(n+1);omega

#check batch_run
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure LeafOutput (entry start t : MachineState) (x : LeafResult) : Prop where
  back : t.pc=(start.getReg .x1 &&& 0xfffffffffffffffe#64)
  sp : t.getReg .x2=0xdffee0#64
  raw : (t.getMem LeafHash.result,t.getMem (LeafHash.result+8),t.getMem (LeafHash.result+16))=Projection.triple 48 x.raw
  registers(q:Reg)(o:Nat)(save:LeafHash.slot q=some o):t.getReg q=entry.getReg q
  mem(a:Word)(range:LeafHash.Outside a):t.getMem a=start.getMem a

theorem leaf_body (entry s:MachineState) (seeds:StartFn) (r:Bool) (k:Fin 4) (tree lf origin:Nat) (cap:Word)
    (pc:s.pc=0x17e8#64) (zero:s.getReg .x30=0#64)
    (st:Static s k.val lf tree origin (params (leafRoute r k.val lf) k.val).len cap)
    (data:Material s origin (params (leafRoute r k.val lf) k.val).len cap
      (params (leafRoute r k.val lf) k.val).cap (seeds (leafRoute r k.val lf) k.val tree lf))
    (initialPart:LeafPrefix.State s [] (params (leafRoute r k.val lf) k.val).len k.val lf tree)
    (out:s.getReg .x6=LeafHash.result) (saves:LeafHash.Saved entry s) :
    SimRun keygenImage s (leafProgram seeds r k.val tree lf) (1900*(params (leafRoute r k.val lf) k.val).len+35)
      (fun t ans fee=>LeafOutput entry s t ans ∧ fee.cycles≤12000*(params (leafRoute r k.val lf) k.val).len+826) := by
  let z:=params (leafRoute r k.val lf) k.val
  have pos:∀(r:Bool)(k:Fin 4),0<(params r k.val).len:=by intro r k;cases r <;>fin_cases k <;>decide +kernel
  have nz:z.len≠0:=Nat.ne_of_gt (pos _ _)
  have bd:=batch_run s k.val lf tree origin z.len cap z.cap (seeds _ k.val tree lf) st data [] 0 z.len rfl
    (Nat.zero_add _) (by simpa only [if_neg nz] using pc) zero initialPart
  let cont (xs:List ChainResult) : OracleComp HashSpec LeafResult := do
    let a←ask (leafQuery k.val lf tree (xs.map ChainResult.last))
    pure ⟨a,xs.map ChainResult.path⟩
  have all:=bd.bind (m₂:=35) (ideal₂:=cont) (P₂:=fun _ _ _ t x fee=>LeafOutput entry s t x ∧ fee.cycles=826)
    (fun t xs _ f _=>by
      have lst:LeafPrefix.State t (xs.map ChainResult.last) z.len k.val lf tree:=by simpa only [List.nil_append] using f.full
      have count:(xs.map ChainResult.last).length=z.len:=by simp [f.leaves]
      have size:(xs.map ChainResult.last).length≤23:=by rw [count];exact lst.bounds.2
      have saved:LeafHash.Saved entry t:=by
        intro q o sl
        have lim:512≤o ∧ o≤600:=by cases q <;>simp [LeafHash.slot] at sl <;>omega
        have area:Cold (LeafHash.sp+BitVec.ofNat 64 o):=by right;simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show LeafHash.sp.toNat=14679168 from rfl,show Chain.sp.toNat=14679168 from rfl];omega
        exact (f.mem _ area).trans (saves q o sl)
      have ptr:t.getReg .x6=LeafHash.result:=(f.regs .x6 (by decide)).trans out
      have q:=LeafHash.final_state t f.endAt f.control.stack ptr k.val lf tree _ size (lst.finished count)
      let finish : Dig→LeafResult:=fun a=>⟨a,xs.map ChainResult.path⟩
      have mapped:=q.map finish
      rw [map_eq_bind_pure_comp] at mapped
      apply mapped.conseq (by decide)
      rintro u val cost ⟨a,⟨rfl,rfl⟩,rfl⟩ _
      let t0:=b1904 t
      let v:=writeHash t0 a
      have vsp:v.getReg .x2=LeafHash.sp:=(writeHash_getReg _ _ _).trans f.control.stack
      have ra:v.getReg .x1=s.getReg .x1:=(writeHash_getReg t0 a .x1).trans ((show t0.getReg .x1=t.getReg .x1 from rfl).trans (f.regs .x1 (by decide)))
      obtain ⟨stk,ret⟩:=LeafHash.return_abi v vsp
      refine ⟨⟨ret.trans (congrArg (· &&& 0xfffffffffffffffe#64) ra),stk,LeafHash.raw_node _ _ f.control.stack ptr f.control.factor,
        LeafHash.saved_regs _ _ _ f.control.stack ptr saved,?_⟩,rfl⟩
      intro x hx
      have cold:Cold x:=by unfold LeafHash.Outside at hx;unfold Cold;change x.toNat<14679168 ∨ 14679168+512≤x.toNat;change x.toNat<14679168 ∨ (14679168+608≤x.toNat ∧ _) at hx;omega
      exact (LeafHash.frame_out _ _ f.control.stack ptr _ hx).trans (f.mem x cold))
  apply all.conseq (Nat.le_refl _)
  rintro t x cost ⟨u,ys,c1,c2,h,_,⟨final,bill⟩,_,rfl⟩ _
  exact ⟨final,by have a:=h.time;change c1.cycles+c2.cycles≤12000*z.len+826;omega⟩

#check leaf_body
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem material_ready {s t:MachineState} (r:Bool) (k:Fin 4) (o:Nat) (lim seed:Nat→Nat)
    (m:Private.Material s o (params r k.val).len (LeafBegin.capSrc r k) lim seed)
    (frame:∀x,LeafInitialize.away x→t.getMem x=s.getMem x) :
    Private.Material t o (params r k.val).len (LeafBegin.capSrc r k) lim seed :=by
  refine ⟨m.room,m.widths,?_,m.span,m.valid,?_⟩
  · intro j hj
    have hh:∀ (r:Bool) (k:Fin 4) (j:Fin 23), LeafInitialize.away (alignToDword (Private.capAt (LeafBegin.capSrc r k) j.val)):=by
      intro r (k:Fin 4) (j:Fin 23);unfold LeafInitialize.away;cases r <;>fin_cases k <;>decide +revert +kernel
    have small:∀(r:Bool)(k:Fin 4),(params r k.val).len≤23:=by intro r (k:Fin 4);cases r <;>fin_cases k <;>decide +kernel
    let idx:Fin 23:=⟨j,by have :=small r k;omega⟩
    have same:t.getWord32 (Private.capAt (LeafBegin.capSrc r k) j)=s.getWord32 (Private.capAt (LeafBegin.capSrc r k) j):=by
      unfold MachineState.getWord32;rw [frame _ (hh r k idx)]
    rw [same];exact m.word j hj
  · intro j hj;dsimp only
    have bound:=m.room
    have low (a:Fin 3):LeafInitialize.away (SeedLoad.addr (o+j)+BitVec.ofNat 64 (8*a.val)):=by
      left;have bit:=a.isLt
      simp only [SeedLoad.addr,←BitVec.ofNat_add,BitVec.toNat_ofNat]
      change _ < 14679168
      rw [Nat.mod_eq_of_lt (by omega)];omega
    have first:LeafInitialize.away (SeedLoad.addr (o+j)):=by simpa using low 0
    rw [frame _ first,frame _ (show LeafInitialize.away (SeedLoad.addr (o+j)+8) from low 1),frame _ (show LeafInitialize.away (SeedLoad.addr (o+j)+16) from low 2)]
    exact m.pool j hj

structure Result (s t:MachineState) (x:LeafResult) : Prop where
  back : t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64)
  sp : t.getReg .x2=LeafPrologue.caller
  raw : (t.getMem LeafHash.result,t.getMem (LeafHash.result+8),t.getMem (LeafHash.result+16))=Projection.triple 48 x.raw
  registers(q:Reg)(o:Nat)(save:LeafHash.slot q=some o):t.getReg q=s.getReg q
  mem(a:Word)(range:LeafHash.Outside a):t.getMem a=s.getMem a

theorem run (s:MachineState) (pc:s.pc=0x1670#64) (seeds:StartFn) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (env:Arguments s (leafRoute r k.val lf) k lf tree sel) (small:lf<2^20) (different:sel≠.ofNat 64 lf)
    (rom:(s.getWord32 (LeafPrologue.lenSlot (leafRoute r k.val lf) k)).toNat=(params (leafRoute r k.val lf) k.val).len)
    (pool:Private.Material s (Pool.base (leafRoute r k.val lf) k lf) (params (leafRoute r k.val lf) k.val).len
      (LeafBegin.capSrc (leafRoute r k.val lf) k) (params (leafRoute r k.val lf) k.val).cap (seeds (leafRoute r k.val lf) k.val tree lf)) :
    SimRun keygenImage s (leafProgram seeds r k.val tree lf) (107+1900*(params (leafRoute r k.val lf) k.val).len)
      (fun t ans fee=>Result s t ans ∧ fee.cycles≤1000000) :=by
  let rt:=leafRoute r k.val lf
  let a:=bodyEntry s rt k
  obtain ⟨boot,ready⟩:=private_open s pc rt k lf tree sel env small different rom
  have data:=material_ready rt k _ _ _ pool ready.mem
  have work:=Private.leaf_body s a seeds r k tree lf _ _ ready.pc ready.zero ready.static data ready.initialPart ready.output ready.saved
  apply (SimRun.steps_then boot work).conseq (by split <;> omega)
  rintro t ans fee ⟨c,⟨h,time⟩,_,rfl⟩ _
  have max:(params (leafRoute r k.val lf) k.val).len≤23:=ready.initialPart.bounds.2
  refine ⟨⟨h.back.trans (congrArg (· &&& 0xfffffffffffffffe#64) ready.ra),h.sp,h.raw,h.registers,?_⟩,?_⟩
  · intro x hx
    have low:LeafInitialize.away x:=by rcases hx with lo|hi;exact Or.inl lo;exact Or.inr hi.1
    exact (h.mem x hx).trans (ready.mem x low)
  · change 34+(if LeafBegin.branch rt k then 47 else 46)+c.cycles≤1000000;split <;>omega

#check run
end ShrincsGolfCandidate.Caps2833.Signer.KGLayer.LeafCall
end
