import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenPairRound
namespace ShrincsGolfCandidate.Sparse2928.KeygenReduce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open KeygenLevels KeygenPairHash KeygenPairRound
set_option maxHeartbeats 800000
set_option maxRecDepth 16500

def Nodes (s : MachineState) (n : Nat) (v : Nat→Node) :=
  ∀ j, j<n → ∀ k : Fin 3,s.getMem (lane j k.val)=which (v j) k

def partialPlane (s : MachineState) (l p : Nat) (old new : Nat→Node) :=
  (∀ j, 2*p≤j → j<count l → ∀ k : Fin 3,s.getMem (lane j k.val)=which (old j) k) ∧
  Nodes s p new

private theorem count_le (l : Fin 8) : count l.val≤256 := by revert l;decide +kernel

private theorem numeric (j : Nat) (small : j<256) (k : Fin 3) : (lane j k.val).toNat=0xff9ce8+24*j+8*k.val := by
  unfold lane KeygenPairHash.slot KeygenLeafStore.slot;simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega

private theorem safe (j : Nat) (small : j<256) (k : Fin 3) : area (lane j k.val) := by
  unfold area;rw [numeric j small k];constructor <;> omega

private theorem different {a b : Nat} (ha : a<256) (hb : b<256) (ne : a≠b) (k : Fin 3) : disjoint (lane a k.val) b := by
  intro z eq;have x:=congrArg BitVec.toNat eq;rw [numeric a ha k,numeric b hb z] at x;omega

theorem sweep (answer : Tape) (i : Nat) (s : MachineState) (l : Fin 8) (old : Nat→Node)
    (state : Inner s l.val 0) (input : Nodes s (count l.val) old) (n : Nat) (bound : n≤cap l.val) :
    let new:=fun j=>combine answer (i+j) j l.val (old (2*j)) (old (2*j+1))
    ∃ t, Trace Images.keygenImage answer i s (34*n) (163*n) n n t ∧ Inner t l.val n ∧ partialPlane t l.val n old new := by
  intro new
  induction n with
  | zero => exact ⟨s,Trace.empty i s,state,⟨fun j _ h=>input j h,fun _ h=>False.elim (by omega)⟩⟩
  | succ n ih =>
    obtain ⟨u,tr,st,plane⟩:=ih (by omega)
    have lim:=cap_lt l
    have double:=width l
    have ml:=count_le l
    let j:Fin 128:=⟨n,by omega⟩
    obtain ⟨t,once,next,words,mem⟩:=step answer (i+n) u l j (by exact bound) st (old (2*n)) (old (2*n+1))
      (plane.1 (2*n) (by omega) (by omega)) (plane.1 (2*n+1) (by omega) (by omega))
    have all:=tr.trans once
    refine ⟨t,all.costs (by omega) (by omega) (by omega) (by omega),next,⟨?_,?_⟩⟩
    · intro a low high k
      have sm : a<256:=by omega
      exact (mem _ (safe a sm k) (different sm (by change n<256;omega) (by change a≠n;omega) k)).trans (plane.1 a (by omega) high k)
    · intro a below k
      by_cases eq : a=n
      · subst a;exact words k
      · have sm : a<256:=by omega
        exact (mem _ (safe a sm k) (different sm (by change n<256;omega) eq k)).trans (plane.2 a (by omega) k)

def offset : Nat→Nat
  | 0=>0
  | n+1=>offset n+cap n
def parentRow (answer : Tape) (i : Nat) (seed : Nat→Node) : Nat→Nat→Node
  | 0=>seed
  | l+1=>fun j=>combine answer (i+offset l+j) j l (parentRow answer i seed l (2*j)) (parentRow answer i seed l (2*j+1))

theorem run (answer : Tape) (i : Nat) (s : MachineState) (seed : Nat→Node) (init : Level s 0) (input : Nodes s 256 seed)
    (lev : Nat) (bound : lev≤8) :
    ∃ t,Trace Images.keygenImage answer i s (34*offset lev+19*lev) (163*offset lev+19*lev) (offset lev) (offset lev) t ∧
      Level t lev ∧ Nodes t (count lev) (parentRow answer i seed lev) := by
  induction lev with
  | zero => exact ⟨s,Trace.empty i s,init,input⟩
  | succ n ih =>
    obtain ⟨u,tr,st,existing⟩:=ih (by omega)
    let l : Fin 8:=⟨n,by omega⟩
    obtain ⟨v,begin,ins,mem⟩:=KeygenLevels.enter u l st
    have slots : Nodes v (count n) (parentRow answer i seed n) := fun j hj k=>(mem _).trans (existing j hj k)
    obtain ⟨w,more,ir,plane⟩:=sweep answer (i+offset n) v l (parentRow answer i seed n) ins slots (cap n) (by rfl)
    obtain ⟨t,stop,out,equal⟩:=KeygenLevels.finish w l ir
    have all:=tr.trans ((Trace.ordinary begin more).trans (Trace.ofSteps stop))
    refine ⟨t,all.costs (by simp only [offset];omega) (by simp only [offset];omega)
      (by simp only [offset];omega) (by simp only [offset];omega),out,?_⟩
    intro j hj k
    have eq : count (n+1)=cap n := by
      have reform (j : Fin 8) : count (j.val+1)=cap j.val := by revert j;decide +kernel
      exact reform l
    exact (equal _).trans (plane.2 j (eq▸hj) k)
end ShrincsGolfCandidate.Sparse2928.KeygenReduce
#print axioms ShrincsGolfCandidate.Sparse2928.KeygenReduce.run
