import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardLevel
namespace ShrincsGolfCandidate.Sparse2928.SignGuardReduce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb SignGuardData
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000
def lev (j:Nat):Fin 4:=⟨min j 3,by omega⟩
def count (row:Fin 11):Nat→Nat
  | 0=>0
  | k+1=>SignGuardLevel.count row (lev k)+count row k

def saved (slot:Fin 180) (v:Option Node129) (i:Fin 180):Option Node129:=if i=slot then v else none
abbrev Openings:=Fin 180→Option Node129
abbrev Plane:=Nat→Node129
structure RowResult where
  plane:Plane
  values:Openings
def model (ans:Tape) (row:Fin 11) (edge:Fin 16) (digits:Fin 4→Fin 12) (addr own chosen:Word) :
    Nat→Nat→Plane→RowResult
  | 0,_,old=>⟨old,fun _=>none⟩
  | k+1,off,old=>
    let l:=lev k
    let fresh:=SignGuardLevel.opening ans off row l edge (digits l) addr own chosen old
    let roots:=SignGuardLevel.roots ans off row l edge (digits l) addr own chosen old
    let next:=model ans row edge digits addr own chosen k (off+SignGuardLevel.count row l) roots
    ⟨next.plane,fun i=>(next.values i).orElse (fun _=>saved (SignGuardRoute.index row l) fresh i)⟩
def Slots (s t:MachineState) (xs:Openings):Prop:=∀ i k,t.getMem (lane i k)=match xs i with
  | none=>s.getMem (lane i k)
  | some v=>which v k
private theorem separate (i j:Fin 180) (ne:i≠j) (k:Fin 3):nonlane (lane i k) j:=by
  intro z eq
  have numer (s:Fin 180) (v:Fin 3):(lane s v).toNat=0xffe178+24*s.val+8*v.val:=by revert s v;decide +kernel
  have v:=congrArg BitVec.toNat eq
  rw [numer,numer] at v
  apply ne
  apply Fin.ext;have:=k.isLt;have:=z.isLt;omega
private theorem slots {s t row l edge digits addr own chosen vals opening}
    (r:SignGuardLevel.Result s t row l edge digits addr own chosen vals opening):
    Slots s t (saved (SignGuardRoute.index row l) opening):=by
  intro i k
  by_cases eq:i=SignGuardRoute.index row l
  · subst i
    have f:=r.signature k
    cases opening <;> simpa [saved] using f
  · rw [saved,if_neg eq];exact r.mem _ (slotShelter i k) (separate i _ eq k)

private theorem together {s t u:MachineState} {x y:Openings} (a:Slots s t x) (b:Slots t u y):
    Slots s u (fun i=>(y i).orElse (fun _=>x i)):=by
  intro i k
  have v:=b i k
  change u.getMem (lane i k)=(match (y i).orElse (fun _=>x i) with | none=>s.getMem (lane i k) | some z=>which z k)
  cases eq:y i <;> rw [eq] at v
  · exact v.trans (a i k)
  · exact v
def away (a:Word):Prop:=∀ i:Fin 180,nonlane a i
structure Complete (s t:MachineState) (row:Fin 11) (edge:Fin 16) (digits:Fin 4→Fin 12)
    (addr own chosen:Word) (res:RowResult):Prop where
  pc:t.pc=0x1978
  cfg:Common t row edge digits addr own chosen
  root:SignGuardParents.atNode t 0 (res.plane 0)
  openings:Slots s t res.values
  regs (r):SignGuardData.kept r=true→t.getReg r=s.getReg r
  mem (a):SignGuardParents.protectedMem a→away a→t.getMem a=s.getMem a

private theorem childWidth (k:Nat) (low:k<3):SignGuardParents.half (lev (k+1))=(SignGuardRoute.n (lev k)).val:=by
  exact (by decide +kernel:∀ x:Fin 3,SignGuardParents.half (lev (x.val+1))=(SignGuardRoute.n (lev x.val)).val) ⟨k,low⟩
private theorem previous (k:Nat) (low:k<3):(lev (k+1)).val-1=(lev k).val:=by unfold lev;simp;omega
theorem run (ans:Tape) (row:Fin 11) (edge:Fin 16) (digits:Fin 4→Fin 12) (addr own chosen:Word)
    (caps:∀ l:Fin 4,l.val≤SignGuardRoute.upper row→(digits l).val≤(SignGuardRoute.cap row l).val)
    (top:Nat) (bound:top<4) (deep:top≤SignGuardRoute.upper row) (off:Nat) (s:MachineState) (old:Plane)
    (input:SignGuardLevel.Input s row (lev top) edge digits addr own chosen old):
    ∃ t k c,Trace Images.signImage ans off s k c (count row (top+1)) (count row (top+1)) t ∧ k≤6000*(top+1) ∧ c≤30000*(top+1) ∧
      Complete s t row edge digits addr own chosen (model ans row edge digits addr own chosen (top+1) off old):=by
  induction top generalizing off s old with
  | zero=>
    have ok:(lev 0).val≤SignGuardRoute.upper row:=Nat.zero_le _
    obtain ⟨u,k,c,once,kb,cb,res⟩:=SignGuardLevel.run ans off s row (lev 0) edge digits addr own chosen old ok (caps _ ok) input
    have trace:Trace Images.signImage ans off s k c (count row 1) (count row 1) u:=by simpa only [count,Nat.add_zero] using once
    refine ⟨u,k,c,trace,by omega,by omega,⟨res.pc,res.cfg,res.parents 0 (by decide),?_,res.regs,fun a h z=>res.mem a h (z _)⟩⟩
    exact slots res
  | succ n ih=>
    have good:(lev (n+1)).val=n+1:=by unfold lev;exact Nat.min_eq_left (by omega)
    have deep':(lev (n+1)).val≤SignGuardRoute.upper row:=by rw [good];exact deep
    obtain ⟨u,k,c,one,kb,cb,r⟩:=SignGuardLevel.run ans off s row (lev (n+1)) edge digits addr own chosen old deep' (caps _ deep') input
    have pos:0<(lev (n+1)).val:=by rw [good];omega
    have next:=r.advance pos
    rw [previous n (by omega)] at next
    let old':=SignGuardLevel.roots ans off row (lev (n+1)) edge (digits (lev (n+1))) addr own chosen old
    have inp:SignGuardLevel.Input u row (lev n) edge digits addr own chosen old':=⟨r.pc.trans (if_neg (Nat.ne_of_gt pos)),
      next.1,next.2,r.cfg,fun j hj=>r.parents j (by rwa [childWidth n (by omega)])⟩
    obtain ⟨t,k',c',rest,nb,nc,final⟩:=ih (by omega) (by omega) (off+SignGuardLevel.count row (lev (n+1))) u old' inp
    have full:=one.trans rest
    refine ⟨t,_,_,full,by omega,by omega,⟨final.pc,final.cfg,final.root,together (slots r) final.openings,
      fun a h=>(final.regs a h).trans (r.regs a h),fun a h z=>(final.mem a h z).trans (r.mem a h (z _))⟩⟩
end ShrincsGolfCandidate.Sparse2928.SignGuardReduce
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardReduce.run
