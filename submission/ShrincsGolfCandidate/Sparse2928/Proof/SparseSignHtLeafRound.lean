import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeafState
namespace ShrincsGolfCandidate.Sparse2928.SignHtLeafRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

def digitsCost (l:Fin 4):Nat:=(1+(SignHtEnds.length l).val)*htL l
def leafOn (ans:Tape) (n:Nat) (sk:SecretKey) (l:Fin 4) (i target:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71) :=
  let tips:=SignHtEnds.arms ans n sk l i.val ds (hit i.val target.val) tree
  loNode (ans (n+digitsCost l) (Frames.leafRequest l.val i.val tree (fun j=>(tips j).1)))

def outputAt (i:Fin 1024) (q:Fin 3):Word:=SignHtLeafStore.slot i.val+W (8*q.val)
def limb (x:Node) (q:Fin 3):Word:=if q.val=0 then x.1 else if q.val=1 then x.2 else 0

structure Output (s t:MachineState) (l:Fin 4) (i:Fin 1024) (v:Fin (htL l)→Node129×Option Node129) (root:Node) : Prop where
  pc:t.pc=SignHtLeafStore.next l (i.val+1)
  count:t.getReg .x9=W (htL l)
  next:t.getReg .x18=W (i.val+1)
  root (q:Fin 3):t.getMem (outputAt i q)=limb root q
  regs (r:Reg):SignHtLeafStart.held r→t.getReg r=s.getReg r
  mem (a:Word):protectedMem a→(∀ q,a≠outputAt i q)→(∀ j:Fin (htL l),nonlane a (SignHtEnds.resultSlot j))→t.getMem a=s.getMem a
  opened (d:Fin (htL l)) (k:Fin 3):t.getMem (lane (SignHtEnds.resultSlot d) k)=
    match (v d).2 with | none=>s.getMem (lane (SignHtEnds.resultSlot d) k) | some y=>which y k
theorem outNat (i:Fin 1024) (k:Fin 3): (outputAt i k).toNat=0xff7c98+24*i.val+8*k.val :=by
  simp only [outputAt,SignHtLeafStore.slot,BitVec.toNat_add,BitVec.toNat_ofNat];have:=i.isLt;have:=k.isLt;omega
theorem slotsSafe (d:Fin 180) (k:Fin 3):protectedMem (lane d k):=by
  unfold protectedMem SignHtLeafStart.area; rw [SignHtEnds.laneNat]
  have ne (a:Word) (h:a.toNat<0xffe178): lane d k≠a:=by intro eq;have z:=congrArg BitVec.toNat eq;rw [SignHtEnds.laneNat] at z;omega
  exact ⟨Or.inr (by omega),Or.inr (by dsimp [dst];omega),Or.inr (by omega),ne _ (by decide),ne _ (by decide)⟩
theorem slotsApart (d:Fin 180) (k:Fin 3) (i:Fin 1024) (q:Fin 3):lane d k≠outputAt i q:=by
  intro h;have a:=congrArg BitVec.toNat h;rw [SignHtEnds.laneNat,outNat] at a;have:=i.isLt;have:=q.isLt;omega
private theorem resultsSafe {a:Word} (h:protectedMem a):SignHtEnds.protectedMem a :=by
  refine ⟨⟨?_,h.2.1⟩,h.2.2.1⟩;have:=h.1;dsimp [src] at *;omega
private theorem boundSteps (l:Fin 4):2326+(199+28*(SignHtEnds.length l).val)*htL l+300+13≤60000 :=by revert l;decide +kernel
private theorem boundCycles (l:Fin 4):2326+(328+157*(SignHtEnds.length l).val)*htL l+1080+13≤260000 :=by revert l;decide +kernel

theorem run (ans:Tape) (n:Nat) (sk:SecretKey) (s:MachineState) (l:Fin 4) (i tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71)
    (good:∀ j,(ds j).val≤(SignHtEnds.length l).val) (cfg:Config s sk l tg tree ds) (pc:s.pc=0x231c)
    (ctr:s.getReg .x9=W (htL l)) (ix:s.getReg .x18=W i.val) :
    ∃ t k c,Trace Images.signImage ans n s k c (digitsCost l+6) (digitsCost l+1) t ∧ k≤60000 ∧ c≤260000 ∧
      Output s t l i (SignHtEnds.arms ans n sk l i.val ds (hit i.val tg.val) tree) (leafOn ans n sk l i tg tree ds) :=by
  obtain ⟨u,pr,head⟩:=SignHtLeafStart.run s l i tg ⟨pc,cfg.stack,ctr,ix,cfg.base,cfg.enabled,cfg.selected⟩
  obtain ⟨z,k,c,ch,hk,hc,row⟩:=SignHtEnds.run ans n sk l i.val ds (hit i.val tg.val) tree u i.isLt good (prepare cfg head) (htL l) (by rfl)
  let tips:=SignHtEnds.arms ans n sk l i.val ds (hit i.val tg.val) tree
  have gh:=gather cfg head row
  obtain ⟨v,p,d,hash,ph,pd,leaf⟩:=SignHtLeafGather.run ans (n+digitsCost l) z l i.val tree (fun j=>(tips j).1) i.isLt gh
  have R (r:Reg) (hr:SignHtLeafStart.held r):v.getReg r=s.getReg r:=by
    have keep_:SignHtEnds.regHeld r:=by cases r <;> first | (unfold SignHtEnds.regHeld SignHtSeedHead.holds;decide) | exact False.elim (absurd hr (by unfold SignHtLeafStart.held;decide))
    exact (leaf.regs r hr).trans ((row.regs r keep_).trans (head.regs r hr))
  have mem (a:Word) (hr:protectedMem a) (no:∀ j:Fin (htL l),nonlane a (SignHtEnds.resultSlot j)):v.getMem a=s.getMem a :=
    (leaf.mem a hr.1 hr.2.1).trans ((row.mem a (resultsSafe hr) (fun j _=>no j)).trans (head.mem a hr.2.2))
  have lim:v.getMem 0xff79d0=W (htN l):=(mem _ (by unfold protectedMem SignHtLeafStart.area;decide) (fun _=>SignHtEnds.beforeResult _ (by decide) _)).trans cfg.leaves
  obtain ⟨t,put,last⟩:=SignHtLeafStore.run v l i (leafOn ans n sk l i tg tree ds) leaf.pc ((R _ (by unfold SignHtLeafStart.held;decide)).trans cfg.stack)
    ((R _ (by unfold SignHtLeafStart.held;decide)).trans cfg.buf) leaf.leaf lim leaf.lo leaf.hi
  have placed (a:Word) (sep:∀ q,a≠outputAt i q):t.getMem a=v.getMem a:=by
    apply last.mem a _ (sep 1) (sep 2);exact fun eq=>sep 0 (eq.trans (BitVec.add_zero _).symm)
  have tr:=Trace.ordinary pr ((ch.trans hash).trans (Trace.ofSteps put))
  have bk:=boundSteps l;have bc:=boundCycles l
  refine ⟨t,_,_,tr,by omega,by omega,last.pc,(last.regs _ (by unfold SignHtLeafStore.held;decide)).trans leaf.count,last.leaf,?_,
    fun r hr=>(last.regs r (by cases r <;> first | (unfold SignHtLeafStore.held;decide) | exact False.elim (absurd hr (by unfold SignHtLeafStart.held;decide)))).trans (R r hr),fun a hr sep no=>(placed a sep).trans (mem a hr no),?_⟩
  · intro q;fin_cases q
    · exact (congrArg t.getMem (BitVec.add_zero _)).trans last.lo
    · exact last.hi
    · exact last.top
  · intro j q
    let dest:=lane (SignHtEnds.resultSlot j) q
    have ok:=slotsSafe (SignHtEnds.resultSlot j) q
    apply (placed dest (slotsApart _ _ _)).trans
    apply (leaf.mem dest ok.1 ok.2.1).trans
    have found:=row.opened j j.isLt q
    change z.getMem dest=(match (tips j).2 with | none=>_ | some y=>_) at found ⊢
    split <;> rename_i eq <;> rw [eq] at found
    · exact found.trans (head.mem dest ok.2.2)
    · exact found
end ShrincsGolfCandidate.Sparse2928.SignHtLeafRound
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeafRound.run
