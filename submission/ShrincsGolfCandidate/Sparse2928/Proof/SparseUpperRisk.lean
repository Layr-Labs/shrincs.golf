import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperWidths
namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf V3.Requests V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000

theorem ready_chain (seen : V3.BlindCore.Record Site) (l : Fin 4) (t : Word) (i : Fin 4096)
    (j : Fin 32) (k : Fin 128) (x : Node129) :
    BindingReady (Frames.stepRequest 0 l i j k t x) seen (chainFrame l t i j k x) := by
  apply BindingReady.of_wide
  · exact step_width l t i j k x
  · intro p hp
    simp only [chainFrame,List.mem_singleton] at hp
    subst p;exact ⟨_,rfl⟩

def Synchronized (seen : V3.BlindCore.Record Site) (history : List Issued) : Prop :=
  ∀ s, seen s=none ↔ ¬Visible history s

theorem ready_merkle (seen : V3.BlindCore.Record Site) (history : List Issued) (sync : Synchronized seen history)
    (l : Fin 4) (t : Word) (p : Fin 2048) (h : Fin 32) (below : h.val<htH l) (a b : Node129) :
    BindingReady (Frames.pairRequest 2 l p h t a b) seen (merkleFrame l t p h a b) := by
  let left := (merkleAt l t (leftIx p) h,siblingLabel a)
  let right := (merkleAt l t (rightIx p) h,siblingLabel b)
  have together : seen left.1=none ↔ seen right.1=none := by
    rw [sync,sync,merkle_visible,merkle_visible]
    exact not_congr (both_children history l t h p below)
  apply BindingReady.of_symmetric (a:=left) (b:=right)
  · exact branch_width l t p h a b
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self ..)
  · exact children_ne l t p h
  · intro x hx
    change x∈[left,right] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨Iff.rfl,together⟩
    · exact ⟨together.symm,Iff.rfl⟩

theorem range_width (l : Fin 4) : htW l-2<128 ∧ 2≤htW l ∧ 1<htL l ∧ htL l≤32 := by
  revert l;decide

def endSite (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin (htL l)) : Site :=
  .link l t i ⟨j.val,lt_of_lt_of_le j.isLt (range_width l).2.2.2⟩ ⟨htW l-2,(range_width l).1⟩

theorem end_seen (history : List Issued) (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin (htL l)) :
    Visible history (endSite l t i j) ↔ Visited history l t i := by
  have w:2≤htW l := (range_width l).2.1
  change ChainVisible _ _ _ _ _ (htW l-2+1) ↔ _
  rw [show htW l-2+1=htW l-1 by omega]
  exact ends_visible history l t i j j.isLt

def endpointPairs (l : Fin 4) (t : Word) (i : Fin 4096) (tips : Fin (htL l)→Node129)
    (j : Fin (htL l)) := (endSite l t i j,fullLabel (tips j))
def leafFrame (l : Fin 4) (t : Word) (i : Fin 4096) (tips : Fin (htL l)→Node129) : Frame Site :=
  ⟨.leaf l t i,List.ofFn (endpointPairs l t i tips)⟩

theorem ready_leaf (seen : V3.BlindCore.Record Site) (history : List Issued) (sync : Synchronized seen history)
    (l : Fin 4) (t : Word) (i : Fin 4096) (tips : Fin (htL l)→Node129) :
    BindingReady (Frames.leafRequest l i t tips) seen (leafFrame l t i tips) := by
  let first : Fin (htL l) := ⟨0,by have := (range_width l).2.2.1;omega⟩
  let second : Fin (htL l) := ⟨1,(range_width l).2.2.1⟩
  let f:=endpointPairs l t i tips
  apply BindingReady.of_symmetric (a:=f first) (b:=f second)
  · exact leaf_width l t i tips
  · exact List.mem_ofFn.mpr ⟨first,rfl⟩
  · exact List.mem_ofFn.mpr ⟨second,rfl⟩
  · simp [f,endpointPairs,endSite,first,second]
  · intro p mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    change (seen (endSite l t i j)=none ↔ seen (endSite l t i first)=none) ∧
      (seen (endSite l t i j)=none ↔ seen (endSite l t i second)=none)
    rw [sync,sync,sync,end_seen,end_seen,end_seen]
    exact ⟨Iff.rfl,Iff.rfl⟩

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.ready_leaf
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.ready_merkle
