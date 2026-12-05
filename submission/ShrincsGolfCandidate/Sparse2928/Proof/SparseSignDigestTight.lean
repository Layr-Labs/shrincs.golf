import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestEnter
namespace ShrincsGolfCandidate.Sparse2928.SignDigestAttempt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignHmsg SignDigestCommon
set_option maxRecDepth 9500
set_option maxHeartbeats 700000

theorem attempt_tight (answer : Tape) (i : Nat) (s : MachineState) (m : Message) (salt : BitVec 128) (n : Nat)
    (pc:s.pc=0x2868) (fix:Registers s) (sources:Sources s m salt) (ctr:s.getReg .x11=BitVec.ofNat 64 n)
    (cap:n<2^25) (table:SignDecodeData.Present s) :
    let d:=answer i (_root_.Sparse2928.digestQ n salt m)
    ∃ k c t, Trace Images.signImage answer i s k c 1 1 t ∧ k≤(if (DigestGate.read d).isSome then 8640 else 676) ∧ c≤(if (DigestGate.read d).isSome then 8640 else 676) ∧
      t.pc=0x2904 ∧ Frame s t ∧
      (match DigestGate.read d with | none => t.getReg .x10=0 | some coords => t.getReg .x10=1 ∧ SignDecodeView.Reader t coords) := by
  intro d
  obtain ⟨k,c,v,setup,ks,cs,atHash,packet,pf⟩:=SignDigestSetup.run s m salt n pc fix sources ctr cap
  have spv := (pf.regs .x2 (by decide)).trans fix.stack
  obtain ⟨q,e,hash,kq,ce,enter,spu,buf,words,mem⟩:=SignHmsg.start answer i v m salt n atHash spv packet
  let u:=called v d
  have pres:SignDecodeData.Present u:=fun adr ad=>(mem adr ad).trans ((pf.mem adr (Or.inr (by omega))).trans (table adr ad))
  have dec0 : ∃ j b t, Steps Images.signImage u j b t ∧
      j≤(if (DigestGate.read d).isSome then 8095 else 151) ∧
      b≤(if (DigestGate.read d).isSome then 8095 else 151) ∧ SignDecodeReturn.ABI u t ∧
      (match DigestGate.read d with | none=>t.getReg .x10=0 | some co=>t.getReg .x10=1 ∧ SignDecodeComplete.Materialized d co t) := by
    cases got:DigestGate.read d with
    | none =>
      exact SignDecodeReturn.reject u d got enter spu rfl buf words (SignDecodeData.constants u pres)
    | some co =>
      exact SignDecodeComplete.accept u d co got enter spu rfl buf rfl words pres
  obtain ⟨j,b,t,dec,jk,bc,abi,sel⟩:=dec0
  have ph:=hash_frame v d spv
  have joined:Frame s t := by
    refine ⟨?_,?_⟩
    · intro reg h
      exact (abi.regs reg (by cases reg <;> first | decide | exact False.elim (absurd h (by decide)))).trans ((ph.regs reg h).trans (pf.regs reg h))
    · intro addr ha;exact (abi.mem addr ha.1).trans ((ph.mem addr ha).trans (pf.mem addr ha.2.1))
  have path:=(Trace.ordinary setup hash).trans (Trace.ofSteps dec)
  refine ⟨_,_,t,path,?_,?_,abi.pc,joined,?_⟩
  · by_cases ok : (DigestGate.read d).isSome=true <;> simp only [ok,Bool.false_eq_true,if_true,if_false] at jk bc ⊢ <;> omega
  · by_cases ok : (DigestGate.read d).isSome=true <;> simp only [ok,Bool.false_eq_true,if_true,if_false] at jk bc ⊢ <;> omega
  cases hd:DigestGate.read d with
  | none => rw [hd] at sel;exact sel
  | some coords =>
    rw [hd] at sel
    exact ⟨sel.1,SignDecodeView.view d coords t hd sel.2⟩
end ShrincsGolfCandidate.Sparse2928.SignDigestAttempt
namespace ShrincsGolfCandidate.Sparse2928.SignDigestSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignDigestCommon SignDecodeDivWord SignDigestAttempt
set_option maxRecDepth 64000
set_option maxHeartbeats 800000
local instance (a : Word) : Decidable (SignDigestAttempt.outside a) := by
  unfold SignDigestAttempt.outside SignDecodeFrame.outside;infer_instance

open private reader_congr from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestSearch
theorem driver_tight (answer : Tape) (m : Message) (salt : BitVec 128) (fuel : Nat) (i n : Nat) (s : MachineState)
    (count : n+fuel=2^25) (nonzero:0<fuel) (pc:s.pc=0x2868) (reg:Registers s)
    (src:Sources s m salt) (table0:SignDecodeData.Present s)
    (r:s.getReg .x11=W n) (c:SignDigestTail.counter s n) :
    let v:=scan answer m salt i n fuel
    ∃ k cost t, Trace Images.signImage answer i s k cost v.2 v.2 t ∧ k≤8650+690*v.2 ∧ cost≤8650+690*v.2 ∧
      v.2≤fuel ∧ Frame s t ∧ Post t v.1 := by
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
    cases hit:DigestGate.read (answer i (_root_.Sparse2928.digestQ n salt m)) with
    | some co =>
      rw [hit] at sel kb cb
      simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at kb cb
      obtain ⟨u,done,pcu,ru,regs,mem⟩:=SignDigestBranch.yes_run t n pc' tr.counter sel.1 copy bound
      have past:=path.trans (Trace.ofSteps done)
      simp only [scan,hit]
      have f:Frame t u:=⟨regs,fun a _ _ => congrFun mem a⟩
      exact ⟨_,_,u,past,by omega,by omega,by omega,tp.trans f,pcu,ru,
        (congrArg (fun m : Word→Word => (m ctrAddr).extractLsb' 0 32) mem).trans copy,reader_congr sel.2 mem⟩
    | none =>
      rw [hit] at sel kb cb
      simp only [Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false] at kb cb
      obtain ⟨u,branch,bpc,ur,uc,uf⟩:=SignDigestBranch.no_run t n pc' tr.counter sel copy bound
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
        refine ⟨_,_,_,finished,by omega,by omega,by omega,fr.trans ⟨rg,fun a _ _ => congrFun me a⟩,fin,x11,?_⟩
        exact (congrArg (fun m : Word→Word=>(m ctrAddr).extractLsb' 0 32) me).trans (full ▸ uc)
      | succ g =>
        rw [if_pos (by omega)] at bpc
        obtain ⟨k2,c2,v,tail,hk,hc,hq,fr2,post⟩:=ih (i+1) (n+1) u (by omega) (by omega) bpc (kept fr reg)
          (sources fr src) (table fr table0) ur uc
        have whole:=past.trans tail
        have unroll : scan answer m salt i n (g+1+1)=
            ((scan answer m salt (i+1) (n+1) (g+1)).1,(scan answer m salt (i+1) (n+1) (g+1)).2+1) := by
          rw [scan,hit]
        rw [unroll];dsimp only
        have one (q : Nat):1+q=q+1 := by omega
        exact ⟨_,_,v,by simpa only [one] using whole,by omega,by omega,by omega,fr.trans fr2,post⟩

end ShrincsGolfCandidate.Sparse2928.SignDigestSearch
namespace ShrincsGolfCandidate.Sparse2928.SignForestEnter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon Requests SignDigestCommon SignDecodeDivWord
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
local instance (x:Word) : Decidable (SignDigestAttempt.outside x) := by
  unfold SignDigestAttempt.outside SignDecodeFrame.outside;infer_instance
local instance (x:Word) : Decidable (SignSalt.outside x) := by unfold SignSalt.outside;infer_instance
open private reject enter from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestEnter
theorem of_fuel_tight (answer : Tape) (i : Nat) (sk : SecretKey) (m : Message) (fuel : Nat) (full : 0+fuel=2^25) (positive : 0<fuel) :
    let input:=SignFront.loaded sk m
    let random:=_root_.Sparse2928.nonceOf (answer i (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))
    let found:=SignDigestSearch.scan answer m random (i+1) 0 fuel
    ∃ k c t, Trace Images.signImage answer i input k c (1+found.2) (1+found.2) t ∧ k≤28000+690*found.2 ∧
      c≤28000+690*found.2 ∧ found.2≤fuel ∧ Post t sk random found.1 := by
  intro input random found
  obtain ⟨k,c,s,init,ki,ci,pre,sk0,ret,outptr,raw⟩:=SignFront.prepared sk m
  obtain ⟨q,e,v,hash,q1,e1,atLoop,regs,src,zero,ctr,table,f⟩:=SignSalt.issue answer i s sk m pre
  obtain ⟨k',c',t,tr,kb,cb,limit,pf,res⟩:=SignDigestSearch.driver_tight answer m random fuel (i+1) 0 v
    full positive atLoop regs src table zero ctr
  change SignDigestSearch.Post t found.1 at res
  have whole:=(Trace.ordinary init hash).trans tr
  have cur:=SignDigestSearch.kept pf regs
  have fresh:=SignDigestSearch.sources pf src
  have skT:t.getReg .x18=0:=(pf.regs .x18 (by decide)).trans ((f.regs .x18 (by decide)).trans sk0)
  change k'≤8650+690*found.2 at kb
  change c'≤8650+690*found.2 at cb
  cases hd:found.1 with
  | none =>
    rw [hd] at res
    obtain ⟨u,final,result⟩:=reject t res.1 sk random
    exact ⟨_,_,u,whole.trans (Trace.ofSteps final),by omega,by omega,limit,result⟩
  | some pair =>
    obtain ⟨n,co⟩:=pair
    rw [hd] at res
    obtain ⟨pc,rc,count,fields⟩:=res
    have safe (a : Word) (during:SignDigestAttempt.outside a) (salting:SignSalt.outside a) (ne:a≠ctrAddr) :
        t.getMem a=s.getMem a :=(pf.mem a during ne).trans (f.mem a salting)
    obtain ⟨u,call,result⟩:=enter t sk random n co pc cur skT count fields fresh.salt0 fresh.salt1
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans (raw 2))
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans (raw 3))
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans ret)
      ((safe _ (by decide +kernel) (by decide +kernel) (by decide)).trans outptr)
    exact ⟨_,_,u,whole.trans (Trace.ofSteps call),by omega,by omega,limit,result⟩
theorem run_tight (answer : Tape) (i : Nat) (sk : SecretKey) (m : Message) :
    let input:=SignFront.loaded sk m
    let random:=_root_.Sparse2928.nonceOf (answer i (_root_.Sparse2928.saltQ (sk.extractLsb' 0 128) m))
    let found:=SignDigestSearch.scan answer m random (i+1) 0 (2^25)
    ∃ k c t, Trace Images.signImage answer i input k c (1+found.2) (1+found.2) t ∧ k≤28000+690*found.2 ∧
      c≤28000+690*found.2 ∧ found.2≤2^25 ∧ Post t sk random found.1 :=
  of_fuel_tight answer i sk m (2^25) (by decide) (by decide)

end ShrincsGolfCandidate.Sparse2928.SignForestEnter
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestEnter.run_tight
