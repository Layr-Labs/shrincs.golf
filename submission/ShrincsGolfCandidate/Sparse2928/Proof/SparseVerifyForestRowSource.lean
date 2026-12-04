import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestEdge
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyLaunch
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestCrownFinish
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestOuter
open VerifyDecodeRouteLow (owner edge)
open VerifyForestEdge (wn)
set_option maxRecDepth 16000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def count (l : Fin 11) (j : Nat) : Nat := if l.val<10 then 6 else if j=3 then 11 else 7
noncomputable def rawDigit (c : DigestGate.Coordinates) (l : Fin 11) (j : Fin 5) : Nat :=
  if h:l.val<10 then (RankedWords.middle (c.2.2.2.2.1 ⟨_,h⟩)).val j
  else (RankedWords.terminal c.2.2.2.2.2).val ⟨min j.val 3,by omega⟩
def last (l : Fin 11) : Fin 5 := ⟨depth l.val,by unfold depth;split <;> decide⟩
def slot (l : Fin 11) (j : Fin 5) : Fin 180 :=
  ⟨baseSlot l.val+j.val,by have :=j.isLt;unfold baseSlot;split <;> omega⟩
def address (c : DigestGate.Coordinates) (l : Fin 11) := wn (c.1.val+2^48*owner c l)
def capLast (l : Fin 11) : Fin 12 := ⟨count l (last l).val,by unfold count;split <;> first | decide | (split <;> decide)⟩
theorem wordBound (c : DigestGate.Coordinates) (l : Fin 11) (j : Fin 5) (d:j.val≤depth l.val) :
    rawDigit c l j ≤ count l j.val := by
  unfold rawDigit count
  split
  next lt=>exact (RankedWords.middle _).property.1 j
  next lt=>
    have ten:l.val=10 :=by have :=l.isLt;omega
    have lim:j.val≤3 :=by simpa [depth,ten] using d
    simpa only [RankedWords.terminalCaps,Nat.min_eq_left lim] using
      ((RankedWords.terminal c.2.2.2.2.2).property.1 ⟨min j.val 3,by omega⟩)
noncomputable def terminalDigit (c : DigestGate.Coordinates) (l : Fin 11) : Fin 12 :=
  ⟨rawDigit c l (last l),lt_of_le_of_lt (wordBound c l (last l) (by rfl)) (capLast l).isLt⟩

structure Source (s : MachineState) (c : DigestGate.Coordinates) (p : Wire.Decoded) where
  readerFields : VerifyDecodeView.Reader s c
  signatureNodes : ∀ k,VerifyWireStep.At s p k

theorem Source.digit {s c p} (f : Source s c p) (l : Fin 11) (j : Fin 5) (d:j.val≤depth l.val) :
    (s.getWord32 (wordAddr l.val j.val)).toNat=rawDigit c l j := by
  unfold rawDigit
  split
  next h=> exact f.readerFields.middle ⟨_,h⟩ j
  next h=>
    have ten:l.val=10 :=by have :=l.isLt;omega
    have lim:j.val≤3 :=by simpa [depth,ten] using d
    simp only [ten,Nat.min_eq_left lim]
    exact f.readerFields.terminal ⟨j.val,Nat.lt_succ_of_le lim⟩

theorem sx (v : BitVec 32) (n : Nat) (eq : v.toNat=n) (small : n<256) :
    v.signExtend 64=wn n := by
  have val : v=BitVec.ofNat 32 n := by rw [←eq];simp
  rw [val]
  have f : ∀ i:Fin 256,(BitVec.ofNat 32 i.val).signExtend 64=wn i.val := by decide +kernel
  exact f ⟨n,small⟩

theorem Source.edge {s c p} (f : Source s c p) (l : Fin 11) : (s.getWord32 (edgeAddr l.val)).signExtend 64=wn (edge c l) := by
  apply sx _ _ (f.readerFields.edges l)
  unfold VerifyDecodeRouteLow.edge;split <;> omega

theorem edge_lt (c : DigestGate.Coordinates) (l : Fin 11) : edge c l<16 := by unfold VerifyDecodeRouteLow.edge;split <;> omega

theorem Source.address {s c p} (f : Source s c p) (l : Fin 11) :
    ((s.getWord32 (ownerAddr l.val)).signExtend 64 <<< 48)+s.getMem reader=address c l := by
  have ow : (s.getWord32 (ownerAddr l.val)).signExtend 64=wn (owner c l) :=
    sx _ _ (f.readerFields.owners l) (Owner.addr_lt _)
  rw [ow,show s.getMem reader=wn c.1.val from f.readerFields.pos,VerifyForestEdge.shifted]
  unfold VerifyForestRows.address wn;rw [←BitVec.ofNat_add,Nat.add_comm]

theorem widen (x:BitVec 1) : x.setWidth 64=topBit64 x := by revert x;decide +kernel

theorem Source.node {s c p} (f : Source s c p) (l : Fin 11) (j : Fin 5) :
    s.getMem (recordAddr l.val j.val)=(p.nodes (slot l j)).1 ∧
    s.getMem (recordAddr l.val j.val+8)=(p.nodes (slot l j)).2.1 ∧
    s.getMem (recordAddr l.val j.val+16)=topBit64 (p.nodes (slot l j)).2.2 := by
  obtain ⟨x,y,z⟩:=f.signatureNodes (slot l j)
  have addr : recordAddr l.val j.val=VerifyWirePayload.slot (slot l j) := by rfl
  change _ ∧ _ ∧ _;rw [addr]
  exact ⟨x,y,z.trans (widen _)⟩

theorem Source.crown {s c p} (f:Source s c p) :
    VerifyForestOuter.Data s (⟨c.2.1.1.val*16+c.2.1.2.val,by have:=c.2.1.1.isLt;have:=c.2.1.2.isLt;omega⟩)
      (wn c.1.val) (fun j=>p.nodes ⟨54+j.val,by omega⟩) := by
  let ii : Fin 64:=⟨c.2.1.1.val*16+c.2.1.2.val,by have:=c.2.1.1.isLt;have:=c.2.1.2.isLt;omega⟩
  have init : s.getWord32 0xffeb10=initialWord ii := by
    apply BitVec.eq_of_toNat_eq
    change VerifyDecodeRouteLow.getU32 s 0xffeb10=_
    rw [f.readerFields.initial]
    change ii.val=ii.val%2^32
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have offsets (j:Fin 6): ptr j.val-16=VerifyWirePayload.slot ⟨54+j.val,by omega⟩ ∧
      ptr j.val-8=VerifyWirePayload.slot ⟨54+j.val,by omega⟩+8 ∧ ptr j.val=VerifyWirePayload.slot ⟨54+j.val,by omega⟩+16 := by revert j;decide +kernel
  refine ⟨init,f.readerFields.pos,?_,?_,?_⟩
  · intro j;rw [(offsets j).1];exact (f.signatureNodes _).1
  · intro j;rw [(offsets j).2.1];exact (f.signatureNodes _).2.1
  · intro j;rw [(offsets j).2.2];exact ((f.signatureNodes _).2.2).trans (widen _)

end ShrincsGolfCandidate.Sparse2928.VerifyForestRows
