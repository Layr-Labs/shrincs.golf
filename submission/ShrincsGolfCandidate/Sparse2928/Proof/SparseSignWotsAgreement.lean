import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsSearch
namespace ShrincsGolfCandidate.Sparse2928.SignWotsSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests OracleComp
open _root_.Sparse2928.Digits SignWotsCall SignWotsAttempt
set_option maxRecDepth 20000
noncomputable def publicSearch (l:Fin 4) (lf:BitVec 12) (tree:Word) (root:Node129) (fuel n:Nat) :=
  PublicSign.search (q l lf tree root) (PublicSign.readDigits l) fuel n
theorem fixed (h:Hash) (l:Fin 4) (lf:BitVec 12) (tree:Word) (root:Node129) (fuel i n:Nat) :
    let found:=scan (fun _=>h) l lf tree root i n fuel
    evalWithAnswerFn h (publicSearch l lf tree root fuel n)=found.1 ∧ Spec.hashCalls h (publicSearch l lf tree root fuel n)=found.2 := by
  induction fuel generalizing i n with
  | zero=>exact ⟨rfl,rfl⟩
  | succ fuel ih=>
    let qry:=q l lf tree root n
    have eq : publicSearch l lf tree root (fuel+1) n=Spec.queryH qry >>= (fun a=>match PublicSign.readDigits l a with
      | some ds => pure (some (n,ds)) | none=>publicSearch l lf tree root fuel (n+1)) := by
      unfold publicSearch;rw [PublicSign.search];congr 1;funext a;cases PublicSign.readDigits l a <;> rfl
    dsimp only
    rw [eq,evalWithAnswerFn_bind,Spec.hashCalls_bind,Spec.hashCalls_queryH]
    have ev:evalWithAnswerFn h (Spec.queryH qry)=h qry:=rfl
    rw [ev]
    cases hit:PublicSign.readDigits l (h qry) with
    | none=>
      have out : scan (fun _=>h) l lf tree root i n (fuel+1)=
           ((scan (fun _=>h) l lf tree root (i+1) (n+1) fuel).1,(scan (fun _=>h) l lf tree root (i+1) (n+1) fuel).2+1) := by
        rw [scan];change (match PublicSign.readDigits l (h qry) with | some ds=>_ | none=>_)=_;rw [hit]
      rw [out]
      obtain ⟨v,c⟩:=ih (i+1) (n+1)
      exact ⟨v,by dsimp only;omega⟩
    | some ds=>
      have out : scan (fun _=>h) l lf tree root i n (fuel+1)=(some (n,ds),1) := by
        rw [scan];change (match PublicSign.readDigits l (h qry) with | some ds=>_ | none=>_)=_;rw [hit]
      rw [out];exact ⟨rfl,rfl⟩

theorem physical (h:Hash) (i:Nat) (s:MachineState) (l:Fin 4) (lf:BitVec 12) (tree:Word) (root:Node129)
    (pc:s.pc=0x2a18) (rg:Registers s l lf tree) (src:Source s root) (data:SignDecodeData.Present s)
    (atN:s.getReg .x14=0) (cnt:ctr s l 0) :
    let p:=publicSearch l lf tree root (cap l) 0
    ∃ k c t, Trace Images.signImage (fun _=>h) i s k c (Spec.hashCalls h p) (Spec.hashCalls h p) t ∧
      k≤380*Spec.hashCalls h p ∧ c≤630*Spec.hashCalls h p ∧ Spec.hashCalls h p≤cap l ∧
      Registers t l lf tree ∧ Frame s t l ∧ Post t l (evalWithAnswerFn h p) := by
  intro p
  obtain ⟨k,c,t,path,kb,cb,lim,reg,fr,post⟩:=driver (fun _=>h) l lf tree root (cap l) i 0 s (Nat.zero_add _) (caps l).2.1 pc rg src data atN cnt
  obtain ⟨ev,cnt⟩:=fixed h l lf tree root (cap l) i 0
  change evalWithAnswerFn h p=_ at ev
  change Spec.hashCalls h p=_ at cnt
  rw [ev,cnt]
  exact ⟨k,c,t,path,kb,cb,lim,reg,fr,post⟩
end ShrincsGolfCandidate.Sparse2928.SignWotsSearch
#print axioms ShrincsGolfCandidate.Sparse2928.SignWotsSearch.physical
