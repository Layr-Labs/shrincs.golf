import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowSource
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowCarry
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestOuter
open VerifyDecodeRouteLow (edge)
open VerifyForestEdge (wn)
set_option maxRecDepth 20000
set_option maxHeartbeats 700000
structure RowStart (s : MachineState) (l : Fin 11) (child : Option Node129) : Prop extends Start s l where
  stride : s.getReg .x17=0x200000000
  out : s.getReg .x19=result
  capEnd : s.getReg .x22=0xffe888
  hasChild : child.isSome=decide (l.val<10)
  previous : ∀ y,child=some y→ s.getMem result=y.1 ∧ s.getMem (result+8)=y.2.1 ∧ s.getMem (result+16)=topBit64 y.2.2

theorem row_frame (s : MachineState) (l : Fin 11) (a : Word) (outside : a.toNat<sp.toNat ∨ src+64≤a.toNat) :
    ((prog l).toState s).getMem a=s.getMem a := by
  apply result_frame_outside_constants (prog l) s sp.toNat (src+64) a outside
  revert l;decide +kernel

theorem loadEdge (s : MachineState) (l : Fin 11) (c : DigestGate.Coordinates) (p : Wire.Decoded) (child : Option Node129)
    (h : RowStart s l child) (d: Source s c p) :
    let t:=(prog l).toState s
    VerifyForestEdge.Input t l.val (edge c l) (last l).val (capLast l).val (terminalDigit c l).val
      (address c l) (p.nodes (slot l (last l))) := by
  intro t
  have loads := values s l
  obtain ⟨lo,hi,bit⟩:=d.node l (last l)
  have v : (s.getWord32 (wordAddr l.val (last l).val)).signExtend 64=wn (terminalDigit c l).val :=
    sx _ _ (d.digit l (last l) (by rfl)) (by have := (terminalDigit c l).isLt;omega)
  have bas : t.getReg .x23=wn (768+4096*l.val) := by fin_cases l <;> rfl
  have shift : t.getReg .x29=(t.getReg .x28 <<< 16) := by fin_cases l <;> rfl
  have ceil : t.getReg .x5=wn (capLast l).val := by fin_cases l <;> rfl
  refine ⟨(actual s l h.toStart).2.1,?_,?_,loads.val.trans v,ceil,bas,?_,loads.rem,loads.initFrame.trans
    (loads.owner.trans (d.address l)),loads.low.trans lo,loads.high.trans hi,loads.bit.trans bit,
    loads.zero4,loads.zero5,loads.zero6,loads.zero7⟩
  · fin_cases l <;> rfl
  · fin_cases l <;> exact h.stride
  · rw [shift,loads.edge,d.edge,VerifyForestEdge.shifted];rfl

noncomputable def tipOn (ans : Tape) (n : Nat) (l : Fin 11) (c : DigestGate.Coordinates) (p : Wire.Decoded) :=
  VerifyForestChain.chainOn ans n l.val (edge c l) (last l).val (address c l) ((capLast l).val-(terminalDigit c l).val)
    (p.nodes (slot l (last l))) (terminalDigit c l).val

noncomputable def leafOn (ans : Tape) (n : Nat) (l : Fin 11) (c : DigestGate.Coordinates) (p : Wire.Decoded) (child : Option Node129) :=
  loNode129 (ans (n+(terminalDigit c l).val) (VerifyForestLeaves.guardQuery l.val (edge c l) (address c l) (tipOn ans n l c p) child))

def external (a : Word) := a.toNat<sp.toNat ∨ src+64≤a.toNat ∧ (a.toNat<result.toNat ∨ result.toNat+24≤a.toNat)

theorem guardPath (ans : Tape) (n : Nat) (s : MachineState) (l : Fin 11) (c : DigestGate.Coordinates) (p : Wire.Decoded)
    (child : Option Node129) (h : RowStart s l child) (d : Source s c p) (aux:VerifyForestCarry.Aux s) :
    let di:=(terminalDigit c l).val
    let y:=leafOn ans n l c p child
    ∃ t k cost, Trace Images.verifyImage ans n s k cost (di+1) (di+1) t ∧ k≤151+17*di ∧ cost≤283+146*di ∧
      t.pc=0x1a28 ∧ t.getReg .x30=y.1 ∧ t.getReg .x29=y.2.1 ∧ t.getReg .x31=topBit64 y.2.2 ∧
      t.getReg .x19=wn (4096*l.val)+1280 ∧
      (VerifyForestRuntime.Registers t l (address c l) ∧ VerifyForestRuntime.Cache t l c p ∧
        t.getReg .x24=wn (depth l.val) ∧ t.getReg .x28=wn (edge c l)) ∧
      (∀ a:Word,external a→t.getMem a=s.getMem a) := by
  intro di y
  let mid:=(prog l).toState s
  obtain ⟨loading,pc,sBound,cBound⟩:=actual s l h.toStart
  have er:=loadEdge s l c p child h d
  obtain ⟨u,k0,c0,advance,kb,cb,upc,low,high,bit,keep⟩:=VerifyForestEdge.reach ans n mid l.val (edge c l) (last l).val
    (capLast l) (terminalDigit c l) (address c l) (p.nodes (slot l (last l))) er
      (wordBound c l (last l) (by rfl)) l.isLt (edge_lt c l) (last l).isLt
  let tip:=tipOn ans n l c p
  have base18 : u.getReg .x18=wn (4096*l.val) := (keep.regs .x18 (by decide)).trans (values s l).base18
  have idx : u.getReg .x29=wn (65536*edge c l) := (keep.regs .x29 (by decide)).trans er.hdrIdx
  have flag : ((u.getReg .x30)!=0)=child.isSome := by
    rw [h.hasChild,keep.regs .x30 (by decide),(values s l).prior]
    fin_cases l <;> rfl
  have frame (a:Word) (ok : src+64≤a.toNat) : u.getMem a=s.getMem a :=
    (keep.mem a (Or.inr (by change 0xffe888≤a.toNat at ok;change 0xffe848≤a.toNat;omega))
       (Or.inr (by change 0xffe888≤a.toNat at ok;change 0xffe868≤a.toNat;omega))).trans (row_frame s l a (Or.inr ok))
  have start : VerifyForestLeaves.Start u child.isSome :=
    ⟨upc,(keep.regs .x2 (by decide)).trans er.spReady,(keep.regs .x19 (by decide)).trans (by fin_cases l <;> exact h.out),
      (keep.regs .x22 (by decide)).trans (by fin_cases l <;> exact h.capEnd),flag⟩
  have guard : VerifyForestLeaves.Guard u l.val (edge c l) (address c l) tip child := by
    refine ⟨start,?_,(keep.regs .x1 (by decide)).trans ((values s l).owner.trans (d.address l)),low,high,bit,?_⟩
    · rw [idx,base18]
      change (wn (65536*edge c l)+wn (4096*l.val))+wn 1024=_
      unfold VerifyForestPairs.raw wn
      rw [←BitVec.ofNat_add,←BitVec.ofNat_add];congr 1;omega
    · intro a hc
      obtain ⟨lo,hi,bit⟩:=h.previous a hc
      exact ⟨(frame _ (by decide)).trans lo,(frame _ (by decide)).trans hi,(frame _ (by decide)).trans bit⟩
  obtain ⟨k1,c1,second,kb1,cb1,done,vlo,vhi,vbit,hdr,rest⟩:=
    VerifyForestLeaves.run ans (n+di) u l.val (edge c l) (address c l) tip child guard l.isLt (by have :=edge_lt c l;omega)
  have finalHead:=hdr.trans (congrArg (·+1280) base18)
  have kept:=VerifyForestCarry.after s u _ l c p h.toStart aux d h.stride h.capEnd keep rest finalHead
  have total:=(Trace.ordinary loading advance).trans second
  refine ⟨_,_,_,total,by dsimp [di] at *; omega, by dsimp [di] at *; omega,done,vlo,vhi,vbit,finalHead,kept,?_⟩
  intro a ext
  change a.toNat<0xffe7a0 ∨ 0xffe888≤a.toNat ∧ (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat) at ext
  apply (rest.mem a (by omega) (by change a.toNat<0xffe828 ∨ 0xffe848≤a.toNat;omega)
    (by change a.toNat<0xffe848 ∨ 0xffe888≤a.toNat;omega)
    (by change a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat;omega)).trans
  apply (keep.mem a (by change a.toNat<0xffe828 ∨ 0xffe848≤a.toNat;omega)
    (by change a.toNat<0xffe848 ∨ 0xffe868≤a.toNat;omega)).trans
  exact row_frame s l a (by change a.toNat<0xffe7a0 ∨ 0xffe888≤a.toNat;omega)

end ShrincsGolfCandidate.Sparse2928.VerifyForestRows
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestRows.guardPath
