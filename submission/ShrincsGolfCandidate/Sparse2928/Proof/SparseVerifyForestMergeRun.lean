import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestMerge
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestMerge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 14000
set_option maxHeartbeats 650000

def memOK (u:Word) := (u.toNat<dst ∨ dst+32≤u.toNat) ∧ (u.toNat<src ∨ src+64≤u.toNat)
def keep (g:Reg) := !([Reg.x5,.x10,.x11,.x12,.x14,.x15,.x20,.x28,.x29,.x30,.x31].contains g)
structure Frame (s t:MachineState) : Prop where
  regs : ∀ r,keep r=true→t.getReg r=s.getReg r
  mem : ∀ u:Word,memOK u→t.getMem u=s.getMem u
def queryFor (l:Fin 11) (i:Fin 16) (j:Fin 4) (a:Word) (x y:Node129) :=
  Frames.pairRequest 5 l.val (i.val/2) j.val a (left i x y) (right i x y)

theorem prepared (s : MachineState) (i : Fin 16) (a : BitVec 256) (o : isOdd i=true ∨ isOdd i=false:=by cases isOdd i <;> simp) :
    let m:=writeHash (beforeHash i s) a
    m.getReg .x2=sp ∧ m.getReg .x7=s.getReg .x7 ∧ m.getReg .x16=s.getReg .x16 ∧
      m.getReg .x18=s.getReg .x18 ∧ m.getReg .x24=s.getReg .x24 ∧ m.getReg .x27=s.getReg .x27 ∧
      m.getReg .x28=parentIndex (s.getReg .x28) := by
  intro m
  rcases o with o|o <;> simp only [m,beforeHash,picked,order,o,if_true,if_false,Bool.false_eq_true] <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resume_frame (s : MachineState) (i:Fin 16) (a:BitVec 256) (ss:s.getReg .x2=sp) : Frame s (done i s a) := by
  constructor
  · intro r kr
    cases o:isOdd i <;> simp only [done,beforeHash,picked,order,o,if_true,if_false,Bool.false_eq_true] <;>
      cases r <;> first | cases (show false=true from kr) | exact ss.symm | rfl
  · intro u ok
    let mid:=picked i s
    have addr : (beforeHash i s).getReg .x12=BitVec.ofNat 64 dst := rfl
    have pr:=result_frame_outside_constants row.res mid src (src+64) u ok.2 (by decide +kernel)
    have o : mid.getMem u=s.getMem u := by cases eq:isOdd i <;> simp only [mid,picked,order,eq,if_true,if_false,Bool.false_eq_true] <;> rfl
    exact (writeHash_frame_outside (beforeHash i s) a u (BitVec.ofNat 64 dst) addr (by decide)
      (by change u.toNat<dst ∨ dst+24<u.toNat;have :=ok.1;omega)).trans (pr.trans o)

theorem run (ans:Tape) (n:Nat) (s:MachineState) (l:Fin 11) (i:Fin 16) (j:Fin 4) (addr:Word) (x y:Node129)
    (h:Need s l i j addr x y) :
    let z:=ans n (queryFor l i j addr x y)
    let v:=projected l j z
    let t:=done i s z
    ∃ k c,Trace Images.verifyImage ans n s k c 1 1 t ∧ k≤42 ∧ c≤171 ∧ t.pc=route j ∧
      t.getReg .x30=v.1 ∧ t.getReg .x29=v.2.1 ∧ t.getReg .x31=topBit64 v.2.2 ∧
      t.getReg .x28=wn (i.val/2) ∧ Frame s t := by
  intro z v t
  let p:=picked i s
  obtain ⟨k,ord,kb,pc⟩:=order_run s i h.pc h.index
  have st:p.getReg .x2=sp := by cases e:isOdd i <;> simp only [p,picked,order,e,if_true,if_false,Bool.false_eq_true] <;> exact h.stack
  obtain ⟨issue,epc⟩:=query ans n .row p 5 l.val (i.val/2) j.val addr _ _ (input s l i j addr x y h)
    (by decide) l.isLt (by have:=i.isLt;omega) (by have:=j.isLt;omega) pc st (by intro e;cases e)
  let m:=writeHash (beforeHash i s) z
  obtain ⟨ms,rm,one,prev,lv,ly,ix⟩:=prepared s i z
  have after:=block_steps back (codeAt_drop Images.verifyImage 0x1a00 640 rfl (by decide)) trivial
    (pin_entry (init_entry m epc) ms)
  have od : (beforeHash i s).getReg .x12=BitVec.ofNat 64 dst := rfl
  have lo : m.getMem 0xffe828=z.extractLsb' 0 64 := by change (writeHash _ _).getMem _=_;rw [writeHash_words _ z _ od];rfl
  have hi : m.getMem 0xffe830=z.extractLsb' 64 64 := by change (writeHash _ _).getMem _=_;rw [writeHash_words _ z _ od];rfl
  have bit : m.getMem 0xffe838=z.extractLsb' 128 64 := by change (writeHash _ _).getMem _=_;rw [writeHash_words _ z _ od];rfl
  have next : t.pc=if CmpOp.ge.eval (m.getReg .x16) (m.getReg .x18) then 0x1754 else 0x1a28 := rfl
  rw [one,prev,h.one,h.previous] at next
  have target: t.pc=route j := next.trans (by fin_cases j <;> rfl)
  have valLo:v.1=z.extractLsb' 0 64 := by simp [v,projected];split <;> rfl
  have valHi:v.2.1=z.extractLsb' 64 64 := by simp [v,projected];split <;> rfl
  have top : t.getReg .x31=topBit64 v.2.2 := by
    change (m.getMem 0xffe838 &&& ((if BitVec.ult ((m.getReg .x24 ||| m.getReg .x27) &&& m.getReg .x7) 1 then 1 else 0)+0xffffffffffffffff)) &&& 1=_
    rw [bit,lv,ly,rm,h.level,h.layer,h.mask];exact topCalc l j z
  have fl:=resume_frame s i z h.stack
  have tr:=(Trace.ordinary ord issue).trans (Trace.ofSteps after)
  have counts:back.res.steps=10 ∧ back.res.cycles=10 := ⟨rfl,rfl⟩
  refine ⟨_,_,tr,by omega,by omega,target,lo.trans valLo.symm,hi.trans valHi.symm,top,?_,fl⟩
  change m.getReg .x28=_
  rw [ix,h.index,parentIndexNat]

end ShrincsGolfCandidate.Sparse2928.VerifyForestMerge
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestMerge.run
