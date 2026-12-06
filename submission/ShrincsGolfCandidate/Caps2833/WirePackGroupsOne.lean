import ShrincsGolfCandidate.Caps2833.WirePackGroupsTail
import ShrincsGolfCandidate.Caps2833.WirePackTables

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
open F5Caps2833.Wire F5Caps2833.Wire.Limbs F5Caps2833.Wire.RV WirePack WirePut
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
attribute [local irreducible] suffix plane
theorem saved_output {s t : MachineState} {raw : Raw} {msk : Mask} {b : Nat} (lo : 0x3000≤b)
    (out : emitted s raw msk) (frame : MemEqOutside (stackFrame b) s t) : emitted t raw msk := by
  apply emitted_of_byte_frame out;intro j;unfold MachineState.getByte;rw [frame]
  intro rng hr;rcases List.mem_singleton.mp hr with rfl
  left;dsimp only;have J:=j.isLt
  simp only [alignToDword_toNat,wireAddress,BitVec.toNat_ofNat];omega

theorem one_group (r : Bool) (m : Material) (valid : Valid r m) (sp : Nat) (gs : GoodSp sp) (g : Fin 5)
    (s : MachineState) (mask : Mask) (p : s.pc=0x2b70#64) (ix : s.getReg .x12=W g.val)
    (f : SimplexRank.Fixed r m sp s) (source : Inputs (sp+32) r m s) (out : emitted s (encode r m) mask) :
    ∃t k c nev,Steps signImage s k c t ∧ c≤12500 ∧ t.pc=(if g.val=4 then 0x2fc4#64 else 0x2b70#64) ∧
      t.getReg .x12=W (g.val+1) ∧ emitted t (encode r m) nev ∧ includesMask mask nev ∧ covers nev (Emit.bitStart g) (Emit.span g) ∧
      RegsPreserved allChanges s t ∧ MemEqOutside (workRanges (sp+32)) s t := by
  have nRange : ∀j : Fin 5,0<nodeCount j ∧ nodeCount j≤36 := by decide +kernel
  obtain ⟨floor,room,align⟩:=gs
  obtain ⟨a,n,c,top,A,costA,pa,B,count,Ra,Ma⟩:=setup_group r m valid sp ⟨floor,room,align⟩ g s p ix f source
  have ⟨fa,sa⟩:=tail_kept ⟨floor,room,align⟩ f source Ra Ma
  have ia: a.getReg .x12=W g.val:=(Ra _ (by decide)).trans ix
  obtain ⟨b,H,pb,k23,k22,Rb,Mb⟩:=node_start g a pa ia count
  have fb:=fixed_keep fa (Rb.mono (by decide))
  have Mb':MemEqOutside (stackFrame (sp+32)) a b:=fun q _=>Mb q
  have sb:=sources_keep (by omega) (by omega) sa (widen_stack Mb')
  obtain ⟨u,n1,c1,newTop,U,costU,pu,bank,Ru,Mu⟩:=node_loop r m valid g (sp+32) (by omega) (by omega) (by omega)
    (nodeCount g) top (nRange g).1 le_rfl b pb (bank_mem B Mb) fb.stack fb.high fb.bank fb.radix k22
    ((Rb _ (by decide)).trans count) k23 sb.high
  have fu:=fixed_keep fb (Ru.mono (by decide))
  have iu: u.getReg .x12=W g.val:=(Ru _ (by decide)).trans ((Rb _ (by decide)).trans ia)
  have before:= (Ma.trans Mb').trans Mu
  obtain ⟨e,n2,c2,nev,E,costE,pe,outE,more,span,Re,Me⟩:=Emit.complete r m valid g (sp+32) newTop
    (by omega) (by omega) (by omega) bank.cap bank.fits bank.canonical u mask pu fu.stack iu fu.fourth fu.bitBase
    fu.bank fu.eight fu.ones bank.length bank.cells (saved_output (by omega) out before)
  obtain ⟨t,Z,last,inc,Rz,Mz⟩:=group_advance g e pe ((Re _ (by decide)).trans iu)
  have r1:RegsPreserved allChanges s b:=Ra.trans Rb (by decide) (by decide)
  have r2:RegsPreserved allChanges s u:=r1.trans Ru (by decide) (by decide)
  have r3:RegsPreserved allChanges s e:=r2.trans Re (by decide) (by decide)
  have price := (nRange g).2
  exact ⟨t,_,_,nev,((((A.trans H).trans U).trans E).trans Z),by omega,last,inc,output_mem outE Mz,
    more,span,r3.trans Rz (by decide) (by decide),fun q h=>(Mz q).trans ((widen_wire Me q h).trans (widen_stack before q h))⟩
#print axioms one_group
end ShrincsGolfCandidate.Caps2833.WirePackProof.Groups
