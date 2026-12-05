import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtEntry
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtBody
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtValues
namespace ShrincsGolfCandidate.Sparse2928.SignHtNative
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits PublicSign
set_option maxRecDepth 12000
set_option maxHeartbeats 750000

def startSlot (l:Fin 4) (j:Nat):Fin 180:=⟨(SignTreeEntry.cursor l+j)%180,Nat.mod_lt _ (by decide)⟩
structure Output (s t:MachineState) (l:Fin 4) (answer:Node129×List Node129):Prop where
  pc:t.pc=0x2a20
  stack:t.getReg .x2=0xffdee0
  held(i:Fin 13):t.getReg (SignHtReturn.tracked.getD i.val .x0)=s.getReg (SignHtReturn.tracked.getD i.val .x0)
  rootLo:t.getMem 0xffe0d8=answer.1.1
  rootHi:t.getMem 0xffe0e0=answer.1.2.1
  rootTop:t.getMem 0xffe0e8=topBit64 answer.1.2.2
  length:answer.2.length=htL l+htH l
  field(j:Nat):j<answer.2.length→Stored t (startSlot l j) (answer.2.getD j zero)
  frame(a:Word):SignHtResult.keep l a→t.getMem a=s.getMem a

theorem physical (h:Hash) (atCall:Nat) (s:MachineState) (sk:SecretKey) (l:Fin 4) (lf:BitVec 12)
    (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71) (index:lf.setWidth 64=W tg.val)
    (ti:tg.val<htN l) (good:∀ j,(ds j).val≤htW l-1) (args:SignTreeEntry.Arguments s l lf tree (fun j=>(ds j).val))
    (data:SignDecodeData.Present s) (lo:s.getMem 16=(Frames.seed sk).1) (hi:s.getMem 24=(Frames.seed sk).2):
    ∃ t k c,Trace Images.signImage (fun _=>h) atCall s k c (SignHtResult.blocks l) (SignHtResult.calls l) t ∧
      k≤62005235 ∧ c≤267005235 ∧ Output s t l (run h (htTree sk l tg.val tree (fun j=>(ds j).val))):=by
  obtain ⟨u,first,init⟩:=SignHtActivate.run s sk l lf tg tree ds index args data lo hi
  obtain ⟨t,k,c,path,bk,bc,res⟩:=SignHtResult.run h atCall s u sk l tg tree ds ti good args.ret init
  have ix:tg.val<2^htH l:=(SignHtResult.physical l).2.2.2.1▸ti
  have eq:=SignHtMeaning.result h sk l tree tg.val (fun j=>(ds j).val) ix
  have length: (run h (htTree sk l tg.val tree (fun j=>(ds j).val))).2.length=htL l+htH l:=by rw [eq];simp [SignHtMeaning.auth_length]
  refine ⟨t,_,_,Trace.ordinary first path,by omega,by omega,res.pc,res.stack,res.regs,?_,?_,?_,length,?_,res.frame⟩
  · rw [eq];exact res.rootLo
  · rw [eq];exact res.rootHi
  · rw [eq];exact res.rootTop
  · intro j hj;rw [length] at hj
    by_cases w:j<htL l
    · let d:Fin (htL l):=⟨j,w⟩
      rw [SignHtMeaning.opening_at h sk l tree tg ds ti d]
      have same (z:Fin (htL l)):startSlot l z.val=SignHtEnds.resultSlot z:=by clear * - l z;revert l z;decide +kernel
      exact same d ▸ res.opened d
    · let d:Fin 10:=⟨j-htL l,by have:htH l≤10:=(SignHtResult.physical l).2.2.1;omega⟩
      have nn:htL l+d.val=j:=by dsimp [d];omega
      have inRoom:d.val<htH l:=by dsimp [d];omega
      rw [←nn,SignHtMeaning.sibling_at h sk l tree tg ds ti d inRoom]
      change Stored t (startSlot l (htL l+d.val)) _
      simpa only [startSlot,SignHtAuth.field,Nat.add_assoc] using res.sibling d inRoom

/-- Direct C call boundary, using the natural digits and 12-bit leaf returned by the native counter search. -/
theorem invoke (h:Hash) (atCall:Nat) (s:MachineState) (sk:SecretKey) (l:Fin 4) (lf:BitVec 12)
    (tree:Word) (ds:Fin (htL l)→Nat) (ti:lf.toNat<htN l) (digits:∀ j,ds j<htW l)
    (args:SignTreeEntry.Arguments s l lf tree ds) (data:SignDecodeData.Present s)
    (lo:s.getMem 16=(Frames.seed sk).1) (hi:s.getMem 24=(Frames.seed sk).2):
    ∃ t k c,Trace Images.signImage (fun _=>h) atCall s k c (SignHtResult.blocks l) (SignHtResult.calls l) t ∧
      k≤62005235 ∧ c≤267005235 ∧ Output s t l (run h (htTree sk l lf.toNat tree ds)):=by
  have wide:htW l≤71:=by clear * - l;revert l;decide +kernel
  let target:Fin 1024:=⟨lf.toNat,lt_of_lt_of_le ti (SignHtResult.physical l).2.1⟩
  let bounded(j:Fin (htL l)):Fin 71:=⟨ds j,lt_of_lt_of_le (digits j) wide⟩
  exact physical h atCall s sk l lf target tree bounded (by apply BitVec.eq_of_toNat_eq;simp [W,target]) ti (fun j=>by have:=digits j;change ds j≤htW l-1;omega) args data lo hi

theorem ledger : (List.ofFn SignHtResult.blocks).sum=2553596 ∧ (List.ofFn SignHtResult.calls).sum=2542076:=by decide +kernel
end ShrincsGolfCandidate.Sparse2928.SignHtNative
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtNative.physical
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtNative.ledger

#print axioms ShrincsGolfCandidate.Sparse2928.SignHtNative.invoke
