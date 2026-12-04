import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerWidth
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
open UpperSecurity (fullLabel siblingLabel fields_pair fieldWide)
set_option maxHeartbeats 800000
set_option maxRecDepth 7500
variable {I : Type}

def Synchronized (prior : I→SampleTape.Fields) (seen : V3.BlindCore.Record Site) :=
  ∀s,seen s=none ↔ ¬Visible prior s

theorem ready_two (prior : I→SampleTape.Fields) (seen : V3.BlindCore.Record Site) (sync : Synchronized prior seen)
    (q : Query) (dest : Site) (a b : Site×V3.BlindCore.Label) (narrow : wideOutput q=false)
    (distinct : a.1≠b.1) (together : Visible prior a.1↔Visible prior b.1) :
    BindingReady q seen ⟨dest,[a,b]⟩ := by
  have same : seen a.1=none ↔ seen b.1=none := (sync _).trans ((not_congr together).trans (sync _).symm)
  apply BindingReady.of_symmetric (a:=a) (b:=b) narrow (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_singleton_self _)) distinct
  intro x m
  change x∈[a,b] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨Iff.rfl,same⟩
  · exact ⟨same.symm,Iff.rfl⟩

def localLeft (p : Fin 8) : Fin 16 := ⟨2*p.val,by omega⟩
def localRight (p : Fin 8) : Fin 16 := ⟨2*p.val+1,by omega⟩

def localFrame (r : RowRef) (addr : Word) (p : Fin 8) (j : Fin r.shape.depth) (x y : Node129) : Frame Site :=
  ⟨.localTree r.number addr ⟨p.val,by omega⟩ ⟨j.val%4,Nat.mod_lt _ (by decide)⟩,
    [(endpoint r addr (localLeft p) j.castSucc,fullLabel x),(endpoint r addr (localRight p) j.castSucc,fullLabel y)]⟩

attribute [local irreducible] ChainVisible Visible endpoint V3.SparseBlindGame.BindingReady

theorem local_ready (prior : I→SampleTape.Fields) (seen : V3.BlindCore.Record Site) (sync : Synchronized prior seen)
    (r : RowRef) (addr : Word) (p : Fin 8) (j : Fin r.shape.depth) (x y : Node129) :
    BindingReady (Frames.pairRequest 5 r.number p j addr x y) seen (localFrame r addr p j x y) := by
  cases v : wideOutput (Frames.pairRequest 5 r.number p j addr x y) with
  | false=>
    apply ready_two prior seen sync _ _ _ _ v
    · change endpoint r addr (localLeft p) j.castSucc≠endpoint r addr (localRight p) j.castSucc
      simp [endpoint,localLeft,localRight]
    · exact (endpoint_known prior r addr (localLeft p) j.castSucc).trans
        ((endpoints_together prior r addr j p.val).trans (endpoint_known prior r addr (localRight p) j.castSucc).symm)
  | true=>
    apply BindingReady.of_wide v
    intro z m
    change z∈[_,_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact ⟨_,rfl⟩

def outerLeft (p : Fin 32) : Fin 64 := ⟨2*p.val,by omega⟩
def outerRight (p : Fin 32) : Fin 64 := ⟨2*p.val+1,by omega⟩

def outerFrame (pos : Position) (p : Fin 32) (j : Fin 6) (x y : Node129) : Frame Site :=
  ⟨.outer (BitVec.ofNat 64 pos.val) p j,[(outerAt pos (outerLeft p) j,siblingLabel x),
    (outerAt pos (outerRight p) j,siblingLabel y)]⟩

theorem outer_ne (pos : Position) (p : Fin 32) (j : Fin 6) (small : j.val≠0→2*p.val+1<32) :
    outerAt pos (outerLeft p) j≠outerAt pos (outerRight p) j := by
  by_cases z:j.val=0
  · simp only [outerAt,if_pos z,ne_eq,Site.localTree.injEq,true_and,and_self,and_true]
    intro eq
    have e:=congrArg Owner.addr ((domain_eq ..).mp eq).2
    rw [owner_addr,owner_addr] at e
    change 2*p.val=2*p.val+1 at e;omega
  · simp only [outerAt,if_neg z,ne_eq,Site.outer.injEq,true_and,and_true,Fin.mk.injEq,outerLeft,outerRight,
      Nat.mod_eq_of_lt (small z),Nat.mod_eq_of_lt (show 2*p.val<32 by have:=small z;omega)]
    omega

theorem outer_width (pos : Position) (p : Fin 32) (j : Fin 6) (x y : Node129) :
    wideOutput (Frames.pairRequest 6 0 p j (BitVec.ofNat 64 pos.val) x y)=false :=
  actual_width _ _ _ (fields_pair 6 0 p j (BitVec.ofNat 64 pos.val) x y (by decide) (by decide) (by omega) (by omega)) rfl

theorem outer_seen_pair (prior : I→SampleTape.Fields) (pos : Position) (p : Fin 32) (j : Fin 6)
    (small : j.val≠0→2*p.val+1<32) :
    Visible prior (outerAt pos (outerLeft p) j) ↔ Visible prior (outerAt pos (outerRight p) j) :=
  (outer_known prior pos (outerLeft p) j (fun z=>by have:=small z;change 2*p.val<32;omega)).trans
    ((outer_pair prior pos j.val p.val j.isLt).trans (outer_known prior pos (outerRight p) j small).symm)

theorem outer_ready (prior : I→SampleTape.Fields) (seen : V3.BlindCore.Record Site) (sync : Synchronized prior seen)
    (pos : Position) (p : Fin 32) (j : Fin 6) (small : j.val≠0→2*p.val+1<32) (x y : Node129) :
    BindingReady (Frames.pairRequest 6 0 p j (BitVec.ofNat 64 pos.val) x y) seen (outerFrame pos p j x y) := by
  exact ready_two prior seen sync _ _ _ _ (outer_width pos p j x y) (outer_ne pos p j small) (outer_seen_pair prior pos p j small)
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.local_ready
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.outer_ready
