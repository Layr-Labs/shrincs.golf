import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestSeed
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafSelect
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafValue
namespace ShrincsGolfCandidate.Sparse2928.SignLeafFirst
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
def zone (a:Word) := (a.toNat<0xffdcb8 ∨ 0xffdcf8≤a.toNat) ∧ (a.toNat<0xffaae8 ∨ 0xffab08≤a.toNat)
local instance (a:Word):Decidable (zone a):=by unfold zone;infer_instance
local instance (r:Reg):Decidable (SignForestSeedHead.held r):=by unfold SignForestSeedHead.held;infer_instance
theorem slotSafe (slot:Fin 180) (q:Fin 3):zone (lane slot q):=by unfold zone;revert slot q;decide +kernel
structure Input (s:MachineState) (sk:SecretKey) (slot:Fin 180) (row i edge depth cap digit:Nat) (addr:Word) : Prop extends SignForestSeedHead.Input s sk row i addr where
  pad:s.getReg .x21=0xffdcd8
  step:s.getReg .x24=0x200000000
  addrReg:s.getReg .x9=addr
  slotReg:s.getReg .x20=lane slot 0
  edgeSafe:accessValid (s.getMem 0xffaad8) 4=true
  edgeZone:zone (alignToDword (s.getMem 0xffaad8))
  edgeVal:s.getWord32 (s.getMem 0xffaad8)=BitVec.ofNat 32 edge
  digitSafe:accessValid (s.getMem 0xffaa28) 4=true
  digitZone:zone (alignToDword (s.getMem 0xffaa28))
  digitVal:s.getWord32 (s.getMem 0xffaa28)=BitVec.ofNat 32 digit
  capVal:s.getMem 0xffaad0=W cap
  tag:s.getMem 0xffaa68=VerifyForestChain.base row 0 depth 0
def model (ans:Tape) (off:Nat) (sk:SecretKey) (row i edge depth cap digit:Nat) (addr own selected:Word) :=
  let a:=ans off (Frames.seedRequest (Frames.seed sk) 1 row i 0 addr)
  let m:=SignLeafSelect.mark own selected i edge cap digit
  iterate ans (off+1) row i depth m addr 0 (loNode129 a) cap
structure Output (s t:MachineState) (slot:Fin 180) (i:Nat) (result:Node129×Option Node129):Prop where
  pc:t.pc=0x1bb4
  low:t.getReg .x10=result.1.1
  high:t.getReg .x11=result.1.2.1
  top:t.getReg .x12=topBit64 result.1.2.2
  index:t.getReg .x26=W i <<< (16:Nat)
  opening (q:Fin 3):t.getMem (lane slot q)=match result.2 with | none=>s.getMem (lane slot q) | some a=>which a q
  regs (r:Reg):SignForestSeedHead.held r→t.getReg r=s.getReg r
  mem (a:Word):zone a→nonlane a slot→t.getMem a=s.getMem a

theorem run (ans:Tape) (off:Nat) (s:MachineState) (sk:SecretKey) (slot:Fin 180) (row:Fin 11)
    (i edge:Fin 16) (depth:Fin 5) (cap digit:Fin 12) (addr:Word) (hd:digit.val≤cap.val)
    (input:Input s sk slot row i edge depth cap digit addr):
    let value:=model ans off sk row i edge depth cap digit addr (s.getReg .x18) (s.getReg .x19)
    ∃ t k c,Trace Images.signImage ans off s k c (1+cap.val) (1+cap.val) t ∧
      k≤192+28*cap.val ∧ c≤323+157*cap.val ∧ Output s t slot i.val value:=by
  intro value
  let seed:=ans off (Frames.seedRequest (Frames.seed sk) 1 row i 0 addr)
  obtain ⟨k0,c0,u,sha,sk0,sc0,p⟩:=SignForestSeed.issue ans off s sk row i addr row.isLt i.isLt input.toInput
  have mem (a:Word) (h:zone a):u.getMem a=s.getMem a:=p.frame a h.1 h.2
  have word (a:Word) (h:zone (alignToDword a)):u.getWord32 a=s.getWord32 a:=
    congrArg (fun w=>extractWord32 w (byteOffset a/4)) (mem _ h)
  have edgeAddr:=mem 0xffaad8 (by decide)
  have dgAddr:=mem 0xffaa28 (by decide)
  obtain ⟨k1,v,select,sk1,selected⟩:=SignLeafSelect.run u i edge cap digit seed hd
    ⟨p.pc,(p.regs _ (by decide)).trans input.sp_,(p.regs _ (by decide)).trans input.ind,
     edgeAddr.symm▸input.edgeSafe,edgeAddr.symm▸(word _ input.edgeZone).trans input.edgeVal,
     dgAddr.symm▸input.digitSafe,dgAddr.symm▸(word _ input.digitZone).trans input.digitVal,
     (mem _ (by decide)).trans input.capVal,p.lo,p.hi,p.more⟩
  let m:=SignLeafSelect.mark (s.getReg .x18) (s.getReg .x19) i.val edge.val cap.val digit.val
  have watch:v.getReg .x13=clock m 0:=by dsimp only [m];rw [←p.regs .x18 (by decide),←p.regs .x19 (by decide)];exact selected.watch
  have vreg (r) (ok:SignLeafSelect.keep r=true) (ho:SignForestSeedHead.held r):=(selected.kept r ok).trans (p.regs r ho)
  have vmem (w:Word) (ok:zone w):=(congrFun selected.mem w).trans (mem w ok)
  obtain ⟨w,begin,atStart⟩:=SignLeafStart.run v slot row i depth.val cap.val m addr (loNode129 seed)
    ⟨selected.pc,(vreg _ (by decide) (by decide)).trans input.sp_,(vreg _ (by decide) (by decide)).trans input.pad,
     (vreg _ (by decide) (by decide)).trans input.buf,(vreg _ (by decide) (by decide)).trans input.step,
     (selected.kept _ (by decide)).trans p.index,(vmem _ (by decide)).trans input.tag,
     (vreg _ (by decide) (by decide)).trans input.addrReg,(vreg _ (by decide) (by decide)).trans input.slotReg,
     (vmem _ (by decide)).trans input.capVal,selected.low,selected.hi,selected.top,watch⟩
  have bm:m<72:=by dsimp [m,SignLeafSelect.mark];split <;> have :=cap.isLt <;> omega
  obtain ⟨t,kk,cc,chain,kb,cb,done,y,f⟩:=SignLeafClimb.run ans (off+1) row.val i.val depth.val m addr 0 cap.val
    (loNode129 seed) w slot row.isLt i.isLt depth.isLt bm (by have:=cap.isLt;omega) atStart.pc atStart.state
  have trace:=sha.trans (Trace.ordinary (select.trans begin) chain)
  refine ⟨t,_,_,trace,by omega,by omega,done,y.low,y.high,y.top,?_,?_,?_,?_⟩
  · exact (f.regs _ (by decide)).trans ((atStart.regs _ (by decide)).trans ((selected.kept _ (by decide)).trans p.index))
  · intro q
    have fs:=f.value q
    change t.getMem (lane slot q)=(match value.2 with | none=>w.getMem (lane slot q) | some a=>which a q) at fs
    rw [fs];cases value.2
    · exact (atStart.mem _ (slotSafe slot q).1).trans (vmem _ (slotSafe slot q))
    · rfl
  · intro r ok
    apply (f.regs r ?_).trans ((atStart.regs r ?_).trans (vreg r ?_ ok))
    all_goals cases r <;> first | decide | exact False.elim (absurd ok (by decide))
  · intro a z nl
    have oz:outside a:=⟨by have:=z.1;change a.toNat<0xffdcb8 ∨ 0xffdcd8≤a.toNat;omega,z.2⟩
    exact (f.mem a oz nl).trans ((atStart.mem a z.1).trans (vmem a z))
end ShrincsGolfCandidate.Sparse2928.SignLeafFirst
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafFirst.run
