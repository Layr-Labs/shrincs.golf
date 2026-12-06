import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafState

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block ShrincsGolfCandidate.Caps2833.Verify
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open private output_words from ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafHash
open private frame from ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafState
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem hash_away (s:MachineState) (raw:BitVec 256) (dst:s.getReg .x12=sp) (a:Word)
    (low:a.toNat<sp.toNat ∨ sp.toNat+32≤a.toNat) :
    (writeHash s raw).getMem a=s.getMem a :=by
  have ne(k:Fin 4):a≠sp+BitVec.ofNat 64 (8*k.val):=by intro h;rw [h] at low;fin_cases k <;> exact (by decide : ¬(_ ∨ _)) low
  apply writeHash_getMem_ne <;>rw [dst]
  · simpa using ne 0
  · exact ne 1
  · exact ne 2
  · exact ne 3

theorem raw_node (s:MachineState) (raw:BitVec 256) (ss:s.getReg .x2=sp) (out:s.getReg .x6=result)
    (fact:s.getReg .x7=22193#64) :
    let t:=completed s raw
    (t.getMem result,t.getMem (result+8),t.getMem (result+16))=Projection.triple 48 raw :=by
  let p:=b252c s
  let u:=writeHash p raw
  have pd:p.getReg .x12=sp:=ss
  have us:u.getReg .x2=sp:=(writeHash_getReg _ _ _).trans ss
  have u6:u.getReg .x6=result:=(writeHash_getReg _ _ _).trans out
  have u7:u.getReg .x7=22193#64:=(writeHash_getReg _ _ _).trans fact
  obtain ⟨v0,v1,v2,v3⟩:=writeHash_getMem_words p raw
  rw [pd] at v0 v1 v2 v3
  change ((finish u).getMem result,(finish u).getMem (result+8),(finish u).getMem (result+16))=_
  rw [output_words u us u6 u7,show u.getMem sp=_ from v0,show u.getMem (sp+8)=_ from v1,
      show u.getMem (sp+16)=_ from v2,show u.getMem (sp+24)=_ from v3,BitVec.add_comm]
  rfl

theorem saved_regs (entry s:MachineState) (raw:BitVec 256) (ss:s.getReg .x2=sp)
    (out:s.getReg .x6=result) (pre:Saved entry s) (r:Reg) (off:Nat) (slotEq:slot r=some off) :
    (completed s raw).getReg r=entry.getReg r :=by
  let p:=b252c s
  let u:=writeHash p raw
  have pd:p.getReg .x12=sp:=ss
  apply restores entry u ((writeHash_getReg _ _ _).trans ss) ((writeHash_getReg _ _ _).trans out) _ r off slotEq
  intro q o val
  have high:512≤o ∧ o≤600:=by cases q <;>simp [slot] at val <;>omega
  have hr:sp.toNat+32≤(sp+BitVec.ofNat 64 o).toNat:=by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show sp.toNat=14678832 from rfl];omega
  exact (hash_away p raw pd _ (Or.inr hr)).trans (pre q o val)

theorem frame_out (s:MachineState) (raw:BitVec 256) (ss:s.getReg .x2=sp) (out:s.getReg .x6=result)
    (a:Word) (no:Outside a) : (completed s raw).getMem a=s.getMem a :=by
  let p:=b252c s
  let u:=writeHash p raw
  have pd:p.getReg .x12=sp:=ss
  have dest:result.toNat≤a.toNat→a.toNat<result.toNat+24→False :=by
    unfold Outside at no
    intro x y
    have h:sp.toNat≤result.toNat:=by decide
    omega
  have ne(k:Fin 3): a≠result+BitVec.ofNat 64 (8*k.val):=by
    intro e;rw [e] at dest;fin_cases k <;>exact dest (by decide) (by decide)
  have f:=frame u ((writeHash_getReg _ _ _).trans ss) ((writeHash_getReg _ _ _).trans out) a
    (by simpa using ne 0) (ne 1) (ne 2)
  have after:u.getMem a=s.getMem a:=by apply hash_away p raw pd;unfold Outside at no;omega
  exact f.trans after

#check raw_node
#check saved_regs
#check frame_out
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafHash
