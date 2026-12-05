import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestTight
namespace ShrincsGolfCandidate.Sparse2928.SignDigestSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignDigestCommon SignDecodeDivWord SignDigestAttempt
set_option maxRecDepth 64000
set_option maxHeartbeats 800000
local instance (a : Word) : Decidable (SignDigestAttempt.outside a) := by
  unfold SignDigestAttempt.outside SignDecodeFrame.outside;infer_instance

open private reader_congr from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestSearch
abbrev neighbor (s : MachineState) := s.getWord32 0xfff25c
private theorem negative_half (s:MachineState) : neighbor (SignDigestBranch.increment s)=neighbor s:=by
  change (replaceWord32 (s.getMem ctrAddr) 0 ((SignDigestTail.inc (SignDigestTail.readWord s)).truncate 32)).extractLsb' 32 32=(s.getMem ctrAddr).extractLsb' 32 32
  exact SignDecodeReadback.word_halves (s.getMem ctrAddr) _ (1:Fin 2) (0:Fin 2)
theorem driver_carry (answer : Tape) (m : Message) (salt : BitVec 128) (fuel : Nat) (i n : Nat) (s : MachineState)
    (count : n+fuel=2^25) (nonzero:0<fuel) (pc:s.pc=0x2868) (reg:Registers s)
    (src:Sources s m salt) (table0:SignDecodeData.Present s)
    (r:s.getReg .x11=W n) (c:SignDigestTail.counter s n) :
    let v:=scan answer m salt i n fuel
    ∃ k cost t, Trace Images.signImage answer i s k cost v.2 v.2 t ∧ k≤8650+690*v.2 ∧ cost≤8650+690*v.2 ∧
      v.2≤fuel ∧ Frame s t ∧ neighbor t=neighbor s ∧ Post t v.1 := by
  induction fuel generalizing n i s with
  | zero => omega
  | succ g ih =>
    dsimp only
    have bound:n<2^25:=by omega
    obtain ⟨k,cost,t,path,kb,cb,pc',pf,sel⟩:=SignDigestAttempt.attempt_tight answer i s m salt n pc reg src r bound table0
    have tp:Frame s t:=⟨pf.regs,fun a h _=>pf.mem a h⟩
    have tr:=kept tp reg
    have copy:SignDigestTail.counter t n := by
      unfold SignDigestTail.counter at *
      rw [pf.mem ctrAddr (by decide +kernel)];exact c
    have half:neighbor t=neighbor s:=congrArg (fun w:Word=>w.extractLsb' 32 32) (pf.mem ctrAddr (by decide +kernel))
    cases hit:DigestGate.read (answer i (_root_.Sparse2928.digestQ n salt m)) with
    | some co =>
      rw [hit] at sel kb cb
      simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at kb cb
      obtain ⟨u,done,pcu,ru,regs,mem⟩:=SignDigestBranch.yes_run t n pc' tr.counter sel.1 copy bound
      have past:=path.trans (Trace.ofSteps done)
      simp only [scan,hit]
      have f:Frame t u:=⟨regs,fun a _ _ => congrFun mem a⟩
      exact ⟨_,_,u,past,by omega,by omega,by omega,tp.trans f,(congrArg (fun m:Word→Word=>(m ctrAddr).extractLsb' 32 32) mem).trans half,pcu,ru,
        (congrArg (fun m : Word→Word => (m ctrAddr).extractLsb' 0 32) mem).trans copy,reader_congr sel.2 mem⟩
    | none =>
      rw [hit] at sel kb cb
      simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at kb cb
      let u:=SignDigestBranch.increment t
      obtain ⟨branch,bpc,ur,uc,uf⟩:=SignDigestBranch.negative t n pc' tr.counter sel copy bound
      have past:=path.trans (Trace.ofSteps branch)
      have fr:Frame s u:=tp.trans ⟨uf.regs,fun a _ ne=>uf.mem a ne⟩
      cases g with
      | zero =>
        have full:n+1=2^25:=by omega
        rw [if_neg (by omega)] at bpc
        have ur':u.getReg .x11=W (2^25) := ur.trans (congrArg W full)
        obtain ⟨endst,terminal,fin,x11,rg,me⟩:=SignDigestBranch.exhausted u bpc ur'
        have finished:=past.trans (Trace.ofSteps terminal)
        simp only [scan,hit]
        refine ⟨_,_,_,finished,by omega,by omega,by omega,fr.trans ⟨rg,fun a _ _ => congrFun me a⟩,(congrArg (fun m:Word→Word=>(m ctrAddr).extractLsb' 32 32) me).trans ((negative_half t).trans half),fin,x11,?_⟩
        exact (congrArg (fun m : Word→Word=>(m ctrAddr).extractLsb' 0 32) me).trans (full ▸ uc)
      | succ g =>
        rw [if_pos (by omega)] at bpc
        obtain ⟨k2,c2,v,tail,hk,hc,hq,fr2,half2,post⟩:=ih (i+1) (n+1) u (by omega) (by omega) bpc (kept fr reg)
          (sources fr src) (table fr table0) ur uc
        have whole:=past.trans tail
        have unroll : scan answer m salt i n (g+1+1)=
            ((scan answer m salt (i+1) (n+1) (g+1)).1,(scan answer m salt (i+1) (n+1) (g+1)).2+1) := by
          rw [scan,hit]
        rw [unroll];dsimp only
        have one (q : Nat):1+q=q+1 := by omega
        exact ⟨_,_,v,by simpa only [one] using whole,by omega,by omega,by omega,fr.trans fr2,half2.trans ((negative_half t).trans half),post⟩

end ShrincsGolfCandidate.Sparse2928.SignDigestSearch
#print axioms ShrincsGolfCandidate.Sparse2928.SignDigestSearch.driver_carry
