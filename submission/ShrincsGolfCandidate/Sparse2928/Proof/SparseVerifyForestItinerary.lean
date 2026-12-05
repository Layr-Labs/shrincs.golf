import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowRun
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestItinerary
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows VerifyForestRuntime VerifyForestClose
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
noncomputable def rowsOn (ans:Tape) (co:DigestGate.Coordinates) (p:Wire.Decoded) : (k:Nat) → k<11 → Nat → Option Node129 → Node129
  | 0,_,n,child=>VerifyForestRowRun.rowOn ans n co p 0 child
  | k+1,small,n,child=>rowsOn ans co p k (by omega) (n+41) (some (VerifyForestRowRun.rowOn ans n co p ⟨k+1,small⟩ child))

theorem run (ans:Tape) (co:DigestGate.Coordinates) (p:Wire.Decoded) (k:Nat) (sm:k<11) (n:Nat)
    (s:MachineState) (child:Option Node129) (h:RowStart s ⟨k,sm⟩ child) (d:Source s co p) (aux:VerifyForestCarry.Aux s) :
    let y:=rowsOn ans co p k sm n child
    let cnt:=41*(k+1)
    ∃ t steps cost,Trace Images.verifyImage ans n s steps cost cnt cnt t ∧ steps≤1180*(k+1) ∧ cost≤6988*(k+1) ∧
      t.pc=0x1b80 ∧ t.getReg .x2=sp ∧ t.getReg .x19=result ∧ t.getReg .x18=reader ∧ t.getMem (sp+8)=VerifyForestOuter.signature ∧
      Stored t y ∧ (∀a:Word,external a→t.getMem a=s.getMem a) := by
  induction k generalizing n s child with
  | zero =>
    obtain ⟨t,k,c,tr,kb,cb,st,a,fr,out⟩:=VerifyForestRowRun.run ans n s co p 0 child h d aux
    have done : t.pc=0x1b80 ∧ t.getReg .x2=sp ∧ t.getReg .x19=result ∧ t.getReg .x18=reader :=out
    exact ⟨t,k,c,tr,kb,cb,done.1,done.2.1,done.2.2.1,done.2.2.2,a.sig,st,fr⟩
  | succ j ih =>
    let l:Fin 11:=⟨j+1,sm⟩
    let cur:=VerifyForestRowRun.rowOn ans n co p l child
    obtain ⟨t,k,c,tr,kb,cb,_,a,fr,out⟩:=VerifyForestRowRun.run ans n s co p l child h d aux
    have next:RowStart t ⟨j,by omega⟩ (some cur) := by
      have z:l.val≠0:=Nat.succ_ne_zero j
      simp only [z,if_false] at out
      have lp:previous l=⟨j,by omega⟩ :=by apply Fin.ext;change j+1-1=j;omega
      rw [lp] at out;exact out
    have input : Source t co p := SourceMove d (fun a bd=>fr a (by
      change 0xffeb08≤a.toNat at bd
      change a.toNat<0xffe7a0 ∨ 0xffe888≤a.toNat ∧ (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat);omega))
    obtain ⟨u,kk,cc,run,kb',cb',pc,sp',result',rd,sg,y,fr'⟩:=ih (by omega) (n+41) t (some cur) next input a
    intro v cnt
    refine ⟨u,kk+k,c+cc,?_,by omega,by omega,pc,sp',result',rd,sg,y,fun a ok=>(fr' a ok).trans (fr a ok)⟩
    have joint:=tr.trans run
    convert joint using 1 <;> dsimp [cnt] <;> omega

def publicSafe (a:Word) := (a.toNat<sp.toNat ∨ VerifyForestBoundary.callerSP.toNat≤a.toNat) ∧
  (a.toNat<result.toNat ∨ result.toNat+24≤a.toNat)
theorem enter_frame (s:MachineState) (a:Word) (ext:publicSafe a) :
    (VerifyForestBoundary.enter.res.toState s).getMem a=s.getMem a := by
  apply Result.toState_getMem_frame
  intro p hp eq
  have finite:VerifyForestBoundary.enter.res.st.mem.all (fun p=>p.1.base.isNone && decide
      (sp.toNat≤p.1.off.toNat ∧ p.1.off.toNat<VerifyForestBoundary.callerSP.toNat ∨
       result.toNat≤p.1.off.toNat ∧ p.1.off.toNat<result.toNat+24))=true := by decide +kernel
  obtain ⟨b,ok⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp finite p hp)
  have none:p.1.base=Option.none:=by simpa using b
  have bound:=of_decide_eq_true ok
  rw [eq] at ext
  unfold publicSafe at ext
  simp only [Addr.eval,none] at ext
  omega

theorem started (s:MachineState) (co:DigestGate.Coordinates) (p:Wire.Decoded) (pk:PublicKey)
    (o:VerifyCaller.Forest s co) (f:VerifyLaunch.Frame s p pk) :
    let t:=VerifyForestBoundary.enter.res.toState s
    Steps Images.verifyImage s 40 40 t ∧ VerifyForestBoundary.Record s t ∧ RowStart t 10 none ∧
      VerifyForestCarry.Aux t ∧ Source t co p := by
  intro t
  have call:VerifyForestBoundary.Call s:=⟨o.pc,f.ret.sp,o.dest,o.table,o.signature⟩
  obtain ⟨tr,pc,rec,stack,stride,buffer,dest,ly,sig,rd,b⟩:=VerifyForestBoundary.enter_steps s call
  have d:Source s co p:=⟨o.fields,f.values⟩
  refine ⟨tr,rec,⟨⟨pc,stack,rfl,rfl,rfl,ly,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,stride,dest,buffer,rfl,?_⟩,
    ⟨rfl,rfl,sig,rd,b⟩,SourceMove d ?_⟩
  · intro y eq;cases eq
  · intro a ge
    apply enter_frame
    change 0xffeb08≤a.toNat at ge
    change (a.toNat<0xffe7a0 ∨ 0xffea70≤a.toNat) ∧ (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat);omega

end ShrincsGolfCandidate.Sparse2928.VerifyForestItinerary
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestItinerary.run
