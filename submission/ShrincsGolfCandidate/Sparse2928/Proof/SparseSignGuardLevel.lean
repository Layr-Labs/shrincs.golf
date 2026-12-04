import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardData
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardMeaning
namespace ShrincsGolfCandidate.Sparse2928.SignGuardLevel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb SignGuardData
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

def chainCount (row:Fin 11) (l:Fin 4):Nat := (SignGuardRoute.cap row l).val*(SignGuardRoute.n l).val
def count (row:Fin 11) (l:Fin 4):Nat:=chainCount row l+SignGuardParents.half l
def ends (ans:Tape) (off:Nat) (row:Fin 11) (l:Fin 4) (edge:Fin 16) (digit:Fin 12)
    (addr own chosen:Word) (old:Nat→Node129):Nat→Node129×Option Node129:=
  SignGuardNodes.words ans off row (SignGuardRoute.shifted row l edge) l (SignGuardRoute.cap row l) digit addr own chosen old
def roots (ans:Tape) (off:Nat) (row:Fin 11) (l:Fin 4) (edge:Fin 16) (digit:Fin 12)
    (addr own chosen:Word) (old:Nat→Node129):Nat→Node129:=
  SignGuardParents.parents ans (off+chainCount row l) row l addr (fun j=>(ends ans off row l edge digit addr own chosen old j).1)
def opening (ans:Tape) (off:Nat) (row:Fin 11) (l:Fin 4) (edge:Fin 16) (digit:Fin 12)
    (addr own chosen:Word) (old:Nat→Node129):Option Node129:=
  SignGuardNodes.opening (fun j=>(ends ans off row l edge digit addr own chosen old j).2) (SignGuardRoute.n l).val

structure Input (s:MachineState) (row:Fin 11) (l:Fin 4) (edge:Fin 16) (digits:Fin 4→Fin 12)
    (addr own chosen:Word) (old:Nat→Node129):Prop where
  pc:s.pc=0x1cdc
  tag:s.getReg .x13=VerifyForestPairs.raw 5 row.val 0 l.val
  level:s.getReg .x14=W l.val
  cfg:Common s row edge digits addr own chosen
  nodes (j:Nat):j<(SignGuardRoute.n l).val→SignGuardParents.atNode s j (old j)

structure Result (s t:MachineState) (row:Fin 11) (l:Fin 4) (edge:Fin 16) (digits:Fin 4→Fin 12)
    (addr own chosen:Word) (values:Nat→Node129) (opened:Option Node129):Prop where
  pc:t.pc=(if l.val=0 then 0x1968 else 0x1cdc)
  advance:0<l.val → t.getReg .x13=VerifyForestPairs.raw 5 row.val 0 (l.val-1) ∧ t.getReg .x14=W (l.val-1)
  cfg:Common t row edge digits addr own chosen
  parents (j:Nat):j<SignGuardParents.half l→SignGuardParents.atNode t j (values j)
  signature (k:Fin 3):t.getMem (lane (SignGuardRoute.index row l) k) = match opened with
    | none=>s.getMem (lane (SignGuardRoute.index row l) k)
    | some v=>which v k
  regs (r:Reg):SignGuardData.kept r=true→t.getReg r=s.getReg r
  mem (a:Word):SignGuardParents.protectedMem a→nonlane a (SignGuardRoute.index row l)→t.getMem a=s.getMem a

private theorem width (l:Fin 4):(SignGuardRoute.n l).val=2*SignGuardParents.half l:=rfl
private theorem stepsBound (row:Fin 11) (l:Fin 4):
    13+18+(34+28*(SignGuardRoute.cap row l).val)*(SignGuardRoute.n l).val+16+37*SignGuardParents.half l+6≤6000 ∧
    13+18+(34+157*(SignGuardRoute.cap row l).val)*(SignGuardRoute.n l).val+16+166*SignGuardParents.half l+6≤30000:=by
  revert row l;decide +kernel

theorem run (ans:Tape) (off:Nat) (s:MachineState) (row:Fin 11) (l:Fin 4) (edge:Fin 16) (digits:Fin 4→Fin 12)
    (addr own chosen:Word) (old:Nat→Node129) (valid:l.val≤SignGuardRoute.upper row)
    (ok:(digits l).val≤(SignGuardRoute.cap row l).val) (input:Input s row l edge digits addr own chosen old):
    ∃ t k c,Trace Images.signImage ans off s k c (count row l) (count row l) t ∧ k≤6000 ∧ c≤30000 ∧
      Result s t row l edge digits addr own chosen (roots ans off row l edge (digits l) addr own chosen old)
        (opening ans off row l edge (digits l) addr own chosen old):=by
  let a:=input.cfg
  obtain ⟨u,i,gate,iBound,uout⟩:=SignGuardCap.run s row l edge (edgePtr row) input.pc a.stack input.level a.rowId a.loc
    (edgeValid row) a.edgeVal
  have ureg (r:Reg) (h:SignGuardCap.kept r=true) := uout.regs r h
  have um (j:Word):u.getMem j=s.getMem j:=congrFun uout.mem j
  have digU:u.getWord32 (SignGuardRoute.digitPtr row l)=(W (digits l).val).truncate 32:=
    (congrArg (fun w=>extractWord32 w (byteOffset (SignGuardRoute.digitPtr row l)/4)) (um _)).trans (a.word l)
  have setup:SignGuardRoute.Setup u row l edge (digits l) addr own chosen:=⟨uout.pc,
    (ureg _ (by decide)).trans a.stack,(ureg _ (by decide)).trans a.baseSig,(ureg _ (by decide)).trans a.buf,
    (ureg _ (by decide)).trans a.pad,(ureg _ (by decide)).trans a.one,(ureg _ (by decide)).trans a.table,
    (ureg _ (by decide)).trans input.level,uout.path,uout.cap,uout.count,(ureg _ (by decide)).trans a.address,
    (ureg _ (by decide)).trans a.owner,(ureg _ (by decide)).trans a.chosen,(um _).trans a.high,(um _).trans a.digitPtr,
    (um _).trans a.rowStart,(um _).trans a.tag,digU⟩
  obtain ⟨v,route,vpc,vi,vm,vr,config⟩:=SignGuardRoute.run u row l edge (digits l) addr own chosen valid setup
  let sz:=SignGuardRoute.n l
  let cnt:=SignGuardRoute.cap row l
  let slot:=SignGuardRoute.index row l
  let f:=ends ans off row l edge (digits l) addr own chosen old
  have startWords:∀ j,j<sz.val→SignGuardParents.atNode v j (old j):=fun j h k=>(congrFun vm _).trans ((um _).trans (input.nodes j h k))
  have sh:=digitShelter row l
  have pos:0<sz.val:=by exact (by decide +kernel : ∀ y:Fin 4,0<(SignGuardRoute.n y).val) l
  obtain ⟨w,kx,cx,chains,kxb,cxb,wpc,_,_,plane,openings,wr,wm⟩:=
    SignGuardNodes.sweep ans off v slot row (SignGuardRoute.shifted row l edge) l cnt (digits l) sz
      addr own chosen _ old ok vpc vi config startWords sh.1 sh.2.1 sh.2.2 sz.val (by rfl) pos
  have regW (r:Reg) (hr:SignGuardNode.kept r=true) (hv:SignGuardRoute.keep r=true) (hu:SignGuardCap.kept r=true):
      w.getReg r=s.getReg r:=(wr r hr).trans ((vr r hv).trans (ureg r hu))
  have memW (a:Word) (ha:SignGuardParents.protectedMem a) (hl:nonlane a slot):w.getMem a=s.getMem a:=
    (wm a (smallOfProtected _ ha) hl ha.2).trans ((congrFun vm a).trans (um a))
  have stackW (a:Nat) (prot:SignGuardParents.protectedMem (W a)) (low:before (W a)):w.getMem (W a)=s.getMem (W a):=
    memW _ prot (beforeNonlane _ low _)
  have pc:w.pc=0x1e34:=by simpa using wpc
  have fold:SignGuardLevels.FoldIn w row l addr:=⟨pc,
    (regW _ (by decide) (by decide) (by decide)).trans a.stack,(regW _ (by decide) (by decide) (by decide)).trans a.buf,
    (regW _ (by decide) (by decide) (by decide)).trans a.address,
    (stackW 0xffaae0 (by unfold SignGuardParents.protectedMem SignGuardPair.area;decide) (by unfold before;decide)).trans a.rowId,
    (regW _ (by decide) (by decide) (by decide)).trans input.level,
    (wr _ (by decide)).trans config.width,
    (regW _ (by decide) (by decide) (by decide)).trans input.tag⟩
  obtain ⟨x,go,cur,xr,xm⟩:=SignGuardLevels.beginPairs w row l addr fold
  have tips (j:Nat) (h:j<2*SignGuardParents.half l):SignGuardParents.atNode x j (f j).1:=
    fun z=>(congrFun xm _).trans (plane.2 j h z)
  obtain ⟨y,pairs,next,values,yr,ym⟩:=SignGuardParents.sweep ans (off+chainCount row l) x row l addr (fun j=>(f j).1)
    cur tips (SignGuardParents.half l) (by rfl)
  have regY (r:Reg) (h1:SignGuardParents.kept r) (h2:SignGuardLevels.kept r=true)
      (h3:SignGuardNode.kept r=true) (h4:SignGuardRoute.keep r=true) (h5:SignGuardCap.kept r=true):y.getReg r=s.getReg r:=
    (yr r h1).trans ((xr r h2).trans (regW r h3 h4 h5))
  have ypc:y.pc=0x1f08:=next.pc.trans (if_pos rfl)
  obtain ⟨t,last,tpc,adv,tr,tm⟩:=SignGuardAdvance.run y row l ypc
    ((regY _ (by unfold SignGuardParents.kept SignGuardPair.held;decide) (by decide) (by decide) (by decide) (by decide)).trans input.tag)
    ((regY _ (by unfold SignGuardParents.kept SignGuardPair.held;decide) (by decide) (by decide) (by decide) (by decide)).trans input.level)
  have finalRegs (r:Reg) (hr:SignGuardData.kept r=true):t.getReg r=s.getReg r:=by
    apply (tr r ?_).trans (regY r ?_ ?_ ?_ ?_ ?_)
    all_goals cases r <;> first | cases (show false=true from hr) | rfl | (unfold SignGuardParents.kept SignGuardPair.held;decide)
  have finalMem (a:Word) (ha:SignGuardParents.protectedMem a) (hl:nonlane a slot):t.getMem a=s.getMem a:=
    (congrFun tm a).trans ((ym a ha).trans ((congrFun xm a).trans (memW a ha hl)))
  have good:quiet s t:=⟨finalRegs,fun a ha hb=>finalMem a ha (beforeNonlane _ hb _)⟩
  have both:=(Trace.ordinary (gate.trans route) chains).trans (Trace.ordinary go (pairs.trans (Trace.ofSteps last)))
  have lim:=stepsBound row l
  change kx≤(34+28*cnt.val)*sz.val at kxb
  change cx≤(34+157*cnt.val)*sz.val at cxb
  change 13+18+(34+28*cnt.val)*sz.val+16+37*SignGuardParents.half l+6≤6000 ∧
    13+18+(34+157*cnt.val)*sz.val+16+166*SignGuardParents.half l+6≤30000 at lim
  refine ⟨t,_,_,both.costs rfl rfl (by change cnt.val*sz.val+(SignGuardParents.half l+0)=cnt.val*sz.val+SignGuardParents.half l;omega) (by change cnt.val*sz.val+(SignGuardParents.half l+0)=cnt.val*sz.val+SignGuardParents.half l;omega),by omega,by omega,
    tpc,adv,a.transport good,?_,?_,finalRegs,finalMem⟩
  · intro j hj k;exact (congrFun tm _).trans (values.2 j hj k)
  · intro k;apply (congrFun tm _).trans ((ym _ (slotShelter slot k)).trans ((congrFun xm _).trans ((openings k).trans ?_)))
    change (match opening ans off row l edge (digits l) addr own chosen old with | none=>v.getMem _ | some y=>which y k)=_
    cases opening ans off row l edge (digits l) addr own chosen old with
    | none=>exact (congrFun vm _).trans (um _)
    | some=>rfl
end ShrincsGolfCandidate.Sparse2928.SignGuardLevel
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardLevel.run
