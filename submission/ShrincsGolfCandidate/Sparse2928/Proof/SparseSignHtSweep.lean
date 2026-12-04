import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtPairRound
namespace ShrincsGolfCandidate.Sparse2928.SignHtReduce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits
open SignHtLevels SignHtPairHash SignHtPairRound
set_option maxHeartbeats 800000
set_option maxRecDepth 16500

def Nodes (s : MachineState) (n : Nat) (v : Nat→Node) :=
  ∀ j, j<n → ∀ k : Fin 3,s.getMem (lane j k.val)=which (v j) k

def partialPlane (s : MachineState) (layer:Fin 4) (l p : Nat) (old new : Nat→Node) :=
  (∀ j, 2*p≤j → j<count layer l → ∀ k : Fin 3,s.getMem (lane j k.val)=which (old j) k) ∧
  Nodes s p new

private theorem count_le (layer:Fin 4) (l : Fin 10) : count layer l.val≤1024 := by revert layer l;decide +kernel

theorem numeric (j : Nat) (small : j<1024) (k : Fin 3) : (lane j k.val).toNat=0xff7c98+24*j+8*k.val := by
  unfold lane SignHtPairHash.slot;simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega

private theorem safe (j : Nat) (small : j<1024) (k : Fin 3) : area (lane j k.val) := by
  unfold area;rw [numeric j small k];constructor <;> omega

private theorem different {a b : Nat} (ha : a<1024) (hb : b<1024) (ne : a≠b) (k : Fin 3) : disjoint (lane a k.val) b := by
  intro z eq;have x:=congrArg BitVec.toNat eq;rw [numeric a ha k,numeric b hb z] at x;omega

theorem sweep (answer : Tape) (i : Nat) (s : MachineState) (layer:Fin 4) (tg:Fin 1024) (tree:Word) (l : Fin 10) (hh:l.val<htH layer) (old : Nat→Node)
    (state : Inner s layer tg tree l.val 0) (input : Nodes s (count layer l.val) old) (n : Nat) (bound : n≤cap layer l.val) :
    let new:=fun j=>combine answer (i+j) j l.val layer tree (old (2*j)) (old (2*j+1))
    ∃ t, Trace Images.signImage answer i s (34*n) (163*n) n n t ∧ Inner t layer tg tree l.val n ∧ partialPlane t layer l.val n old new ∧ ∀ a, preserved a → t.getMem a=s.getMem a := by
  intro new
  induction n with
  | zero => exact ⟨s,Trace.empty i s,state,⟨fun j _ h=>input j h,fun _ h=>False.elim (by omega)⟩,fun _ _=>rfl⟩
  | succ n ih =>
    obtain ⟨u,tr,st,plane,prev⟩:=ih (by omega)
    have lim:=cap_lt layer l
    have double:=width layer l hh
    have ml:=count_le layer l
    let j:Fin 512:=⟨n,by omega⟩
    obtain ⟨t,once,next,words,mem⟩:=step answer (i+n) u l j layer tg tree (by exact bound) st (old (2*n)) (old (2*n+1))
      (plane.1 (2*n) (by omega) (by omega)) (plane.1 (2*n+1) (by omega) (by omega))
    have all:=tr.trans once
    refine ⟨t,all.costs (by omega) (by omega) (by omega) (by omega),next,⟨?_,?_⟩,fun a ha=>(mem a ha.1 (no_write j a ha.2)).trans (prev a ha)⟩
    · intro a low high k
      have sm : a<1024:=by omega
      exact (mem _ (safe a sm k) (different sm (by change n<1024;omega) (by change a≠n;omega) k)).trans (plane.1 a (by omega) high k)
    · intro a below k
      by_cases eq : a=n
      · subst a;exact words k
      · have sm : a<1024:=by omega
        exact (mem _ (safe a sm k) (different sm (by change n<1024;omega) eq k)).trans (plane.2 a (by omega) k)


end ShrincsGolfCandidate.Sparse2928.SignHtReduce
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtReduce.sweep
