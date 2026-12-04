import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsDecision
namespace ShrincsGolfCandidate.Sparse2928.SignWotsSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignWotsCall SignWotsAttempt
set_option maxRecDepth 22000
set_option maxHeartbeats 700000

def scan (a:Tape) (l:Fin 4) (lf:BitVec 12) (tree:Word) (root:Node129) (i n:Nat) :
    Nat→ Option (Nat × (Fin (htL l)→Nat)) × Nat
  | 0=>(none,0)
  | k+1=>match PublicSign.readDigits l (a i (q l lf tree root n)) with
    | some ds => (some (n,ds),1)
    | none => let next:=scan a l lf tree root (i+1) (n+1) k
              (next.1,next.2+1)

def Post (t:MachineState) (l:Fin 4) : Option (Nat × (Fin (htL l)→Nat)) → Prop
  | none => t.pc=0x2af8 ∧ t.getReg .x5=1 ∧ t.getReg .x10=1
  | some (n,ds) => t.pc=0x2a6c ∧ t.getReg .x14=W n ∧ ctr t l n ∧ slots t l ds

theorem driver (answer:Tape) (l:Fin 4) (lf:BitVec 12) (tree:Word) (root:Node129)
    (fuel i n:Nat) (s:MachineState) (count:n+fuel=cap l) (pos:0<fuel) (pc:s.pc=0x2a18)
    (rg:Registers s l lf tree) (src:Source s root) (data:SignDecodeData.Present s)
    (atN:s.getReg .x14=W n) (cnt:ctr s l n) :
    let result:=scan answer l lf tree root i n fuel
    ∃ k c t, Trace Images.signImage answer i s k c result.2 result.2 t ∧
      k≤380*result.2 ∧ c≤630*result.2 ∧ result.2≤fuel ∧
      Registers t l lf tree ∧ Frame s t l ∧ Post t l result.1 := by
  induction fuel generalizing i n s with
  | zero=>omega
  | succ fuel ih=>
    dsimp only
    have bound:n<cap l:=by omega
    obtain ⟨k,c,t,path,kb,cb,tp,rg',cnt',frame,value,sl⟩:=attempt answer i s l lf tree root n pc rg src data atN cnt bound
    cases hit:PublicSign.readDigits l (answer i (q l lf tree root n)) with
    | some ds=>
      rw [hit] at value
      obtain ⟨u,finish,up,rr,ru,cu,fu,mem⟩:=SignWotsDecision.yes t l lf tree n tp rg' value cnt' bound
      have usd:slots u l ds:= fun j=>(congrArg (fun m=>SignDecodeReadback.read32 m (SignWotsBodies.slot j.val)) mem).trans ((sl ds hit) j)
      simp only [scan,hit]
      exact ⟨_,_,u,path.trans (Trace.ofSteps finish),by omega,by omega,by omega,ru,frame.trans fu,up,rr,cu,usd⟩
    | none=>
      rw [hit] at value
      obtain ⟨u,b,where_,rr,ru,cu,fu⟩:=SignWotsDecision.no t l lf tree n tp rg' value cnt' bound
      have fr:=frame.trans fu
      have current:=path.trans (Trace.ofSteps b)
      cases fuel with
      | zero=>
        have full:n+1=cap l:=by omega
        rw [if_neg (by omega)] at where_
        rw [full] at rr
        obtain ⟨v,stop,vp,v5,v10,rv,fv⟩:=SignWotsDecision.exhausted u l lf tree where_ ru rr
        have done:=current.trans (Trace.ofSteps stop)
        simp only [scan,hit]
        exact ⟨_,_,v,done,by omega,by omega,by omega,rv,fr.trans fv,vp,v5,v10⟩
      | succ fuel=>
        rw [if_pos (by omega)] at where_
        obtain ⟨k2,c2,v,vpath,vkb,vcb,vlim,rv,fv,done⟩:=ih (i+1) (n+1) u (by omega) (by omega)
          where_ ru (original fr src) (table fr data) rr cu
        have allPath:=current.trans vpath
        have unroll : scan answer l lf tree root i n (fuel+1+1) =
            ((scan answer l lf tree root (i+1) (n+1) (fuel+1)).1,(scan answer l lf tree root (i+1) (n+1) (fuel+1)).2+1) := by rw [scan,hit]
        rw [unroll];dsimp only
        have one (q:Nat):1+q=q+1:=by omega
        exact ⟨_,_,v,by simpa only [one] using allPath,by omega,by omega,by omega,rv,fr.trans fv,done⟩
end ShrincsGolfCandidate.Sparse2928.SignWotsSearch
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsSearch.driver
