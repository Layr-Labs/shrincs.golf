import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsAttempt
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsBranch
namespace ShrincsGolfCandidate.Sparse2928.SignWotsDecision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignWotsCall SignWotsAttempt SignWotsControl SignWotsBranch
set_option maxRecDepth 18000
set_option maxHeartbeats 700000

theorem yes (s:MachineState) (l:Fin 4) (lf:BitVec 12) (tree:Word) (n:Nat)
    (pc:s.pc=0x2a4c) (rg:Registers s l lf tree) (rv:s.getReg .x10=1) (cnt:ctr s l n) (hn:n<cap l) :
    ∃ t,Steps Images.signImage s 4 4 t ∧ t.pc=0x2a6c ∧ t.getReg .x14=W n ∧ Registers t l lf tree ∧
      ctr t l n ∧ Frame s t l ∧ t.mem=s.mem := by
  have lim:=caps l
  obtain ⟨v,go,vp,vr,sp,sav,mem⟩:=chosen s l n true pc rg.slot rv cnt (by omega)
  have vf:Frame s v l:=fromUnchanged sav mem
  have rg':=kept vf rg (sp.trans rg.sp)
  obtain ⟨t,last,where_,rr,sp',sav',mem'⟩:=check v l n vp rg'.one rg'.bits vr (by omega)
  rw [if_neg (by omega)] at where_
  have f:Frame s t l:=vf.trans (fromUnchanged sav' mem')
  have eq:=mem'.trans mem
  exact ⟨t,go.trans last,where_,rr,kept f rg (sp'.trans rg'.sp),
    (congrArg (fun m=>SignDecodeReadback.read32 m (addr l)) eq).trans cnt,f,eq⟩

theorem no (s:MachineState) (l:Fin 4) (lf:BitVec 12) (tree:Word) (n:Nat)
    (pc:s.pc=0x2a4c) (rg:Registers s l lf tree) (rv:s.getReg .x10=0) (cnt:ctr s l n) (hn:n<cap l) :
    ∃ t,Steps Images.signImage s 6 6 t ∧ t.pc=(if n+1<cap l then 0x2a18 else 0x2a64) ∧
      t.getReg .x14=W (n+1) ∧ Registers t l lf tree ∧ ctr t l (n+1) ∧ Frame s t l := by
  have lim:=caps l
  obtain ⟨v,go,vp,vr,sp,sav,mem⟩:=chosen s l n false pc rg.slot rv cnt (by omega)
  have vf:Frame s v l:=fromUnchanged sav mem
  have rg':=kept vf rg (sp.trans rg.sp)
  obtain ⟨t,last,where_,rr,sp',sav',mem'⟩:=bump v l vp rg'.slot rg'.bits
  have incv:increment v = W (n+1) := (congrArg SignDigestTail.inc vr).trans (SignDigestTail.inc_nat n (by omega))
  rw [incv] at rr where_ mem'
  rw [cpu_cmp l (n+1) (by omega)] at where_
  obtain ⟨ct,nh,me⟩:=touched mem'
  have f:Frame s t l:=vf.trans ⟨sav',nh,fun a _ ne=>me a ne⟩
  exact ⟨t,go.trans last,where_,rr,kept f rg (sp'.trans rg'.sp),ct,f⟩

theorem exhausted (s:MachineState) (l:Fin 4) (lf:BitVec 12) (tree:Word)
    (pc:s.pc=0x2a64) (rg:Registers s l lf tree) (rr:s.getReg .x14=W (cap l)) :
    ∃ t,Steps Images.signImage s 4 4 t ∧ t.pc=0x2af8 ∧ t.getReg .x5=1 ∧ t.getReg .x10=1 ∧
      Registers t l lf tree ∧ Frame s t l := by
  obtain ⟨v,go,vp,_,sp,sav,mem⟩:=check s l (cap l) pc rg.one rg.bits rr (Nat.le_refl _)
  rw [if_pos rfl] at vp
  obtain ⟨t,z,stop,r5,r10,tsp,ts,tm⟩:=halt v vp
  have f:Frame s t l:=(fromUnchanged (l:=l) sav mem).trans (fromUnchanged ts tm)
  exact ⟨_,go.trans z,stop,r5,r10,kept f rg (tsp.trans (sp.trans rg.sp)),f⟩
end ShrincsGolfCandidate.Sparse2928.SignWotsDecision
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsDecision.yes
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsDecision.no
