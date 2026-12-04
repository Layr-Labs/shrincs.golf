import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeavesState
namespace ShrincsGolfCandidate.Sparse2928.SignHtLeaves
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk SignHtLeafRound
open _root_.Sparse2928.Digits
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

theorem run (ans:Tape) (atCall:Nat) (sk:SecretKey) (s:MachineState) (l:Fin 4) (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71)
    (good:∀ j,(ds j).val≤(SignHtEnds.length l).val) (cfg:Config s sk l tg tree ds) (pc:s.pc=0x2334)
    (ctr:s.getReg .x9=W (htL l)) (idx:s.getReg .x18=0) (n:Nat) (bound:n≤htN l) :
    ∃ t k c,Trace Images.signImage ans atCall s k c ((digitsCost l+6)*n) ((digitsCost l+1)*n) t ∧
      k≤60000*n ∧ c≤260000*n ∧ Row s t l tg (leafAt ans atCall sk l tg tree ds) (openedAt ans atCall sk l tg tree ds) n :=by
  have shape:0<htN l ∧ htN l≤1024:=by clear * - l;revert l;decide +kernel
  induction n with
  | zero =>
    refine ⟨s,0,0,Trace.empty _ _,by simp,by simp,?_,ctr,idx,fun _ _=>rfl,fun _ _ _=>rfl,?_,?_⟩
    · rw [SignHtLeafStore.next,if_neg (by omega)];exact pc
    · intro i hi;omega
    · intro j q;simp
  | succ n ih =>
    obtain ⟨u,k,c,path,kb,cb,row⟩:=ih (by omega)
    let i:Fin 1024:=⟨n,by omega⟩
    obtain ⟨t,kk,cc,one,nb,nc,v⟩:=SignHtLeafRound.run ans (startAt atCall l n) sk u l i tg tree ds good (config cfg row)
      (row.pc.trans (if_neg (by omega))) row.count row.index
    have all:=path.trans one
    refine ⟨t,_,_,all.costs rfl rfl (by rw [Nat.mul_succ]) (by rw [Nat.mul_succ]),by omega,by omega,v.pc,v.count,v.next,
      fun r hr=>(v.regs r hr).trans (row.regs r hr),?_,?_,?_⟩
    · intro a okay no
      have d(q:Fin 3):a≠outputAt i q:=by
        intro eq;have split:=okay.2;rw [eq,outNat] at split;have:=i.isLt;have:=q.isLt;omega
      exact (v.mem a okay.1 d no).trans (row.mem a okay no)
    · intro j hj q
      by_cases same:j=i
      · subst j;exact v.root q
      · have lt:j.val < i.val:=by
          have nz:j.val≠n:=fun e=>same (Fin.ext e);change j.val<n;omega
        exact (v.mem _ (rootSafe j q) (distinct lt q) (fun _ a=>(slotsApart _ a j q).symm)).trans (row.root j lt q)
    · intro j q
      have chosen:=v.opened j q
      by_cases same:i=tg
      · subst tg
        have eq:(if i.val<n+1 then openedAt ans atCall sk l i tree ds j else none)=openedAt ans atCall sk l i tree ds j:=if_pos (by change n<n+1;omega)
        rw [eq]
        have before:=row.opened j q
        rw [if_neg (by change ¬ n<n;omega)] at before
        have yes:hit i.val i.val=true:=by simp [hit]
        rw [yes] at chosen
        change t.getMem (lane (SignHtEnds.resultSlot j) q)=(match openedAt ans atCall sk l i tree ds j with | none=>_ | some z=>_) at chosen ⊢
        split <;> rename_i eq <;> rw [eq] at chosen
        · exact chosen.trans before
        · exact chosen
      · have neq:i.val≠tg.val:=fun e=>same (Fin.ext e)
        have no:hit i.val tg.val=false:=by simp [hit,neq]
        rw [no] at chosen
        have nil:(SignHtEnds.arms ans (startAt atCall l n) sk l i.val ds false tree j).2=none:=untouched .. 
        rw [nil] at chosen
        have equiv : (tg.val<n+1) ↔ tg.val<n:=by change n≠tg.val at neq;omega
        simpa only [equiv] using chosen.trans (row.opened j q)
end ShrincsGolfCandidate.Sparse2928.SignHtLeaves
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeaves.run
