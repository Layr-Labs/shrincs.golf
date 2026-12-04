import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerForest
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests PublicVerify PublicSign
set_option maxRecDepth 12000
set_option maxHeartbeats 650000
variable {K J : Type}

theorem chain_labels (kind layer index digit : Nat) (addr : Word) (start : Nat) (x : Expr K) (n : Nat) :
    (climbChain kind layer index digit addr start x n).labels=x.labels := by
  induction n generalizing start x with
  | zero=>rfl
  | succ n ih=>exact ih _ _

theorem at_mem (k : K) (kind layer ix lev : Nat) (addr : Word) (x y : Expr K) :
    k∈(joinAt kind layer ix lev addr x y).labels ↔ k∈x.labels ∨ k∈y.labels := by
  by_cases e:ix%2=0 <;> simp only [joinAt,e,if_true,if_false,Expr.labels,List.mem_append] <;> tauto

theorem fold_kept (k : K) (f : Expr K→J→Expr K) (items : List J) (u : Expr K)
    (keep : ∀x j,k∈x.labels→k∈(f x j).labels) (h : k∈u.labels) : k∈(items.foldl f u).labels := by
  induction items generalizing u with
  | nil=>exact h
  | cons j js ih=>exact ih _ (keep _ _ h)

theorem fold_inserted (k : K) (f : Expr K→J→Expr K) (items : List J) (u : Expr K) (j : J) (hj : j∈items)
    (keep : ∀x a,k∈x.labels→k∈(f x a).labels) (inserted : ∀x,k∈(f x j).labels) : k∈(items.foldl f u).labels := by
  induction items generalizing u with
  | nil=>simp at hj
  | cons a xs ih=>rcases List.mem_cons.mp hj with rfl|hs;exact fold_kept k f xs (f u j) keep (inserted u);exact ih _ hs

theorem climb_mem {s : GuardShape} (n : Fin 11) (r : OpenRow s) (g : Coordinate s→Expr K) (k : K) (u : Expr K) (j : Fin s.depth) :
    k∈(rowStep n r g u j).labels ↔ k∈u.labels ∨ k∈(g j.castSucc).labels := by
  simp only [rowStep,at_mem,chain_labels]

theorem row_child {s : GuardShape} (n : Fin 11) (r : OpenRow s) (g : Coordinate s→Expr K) (k : K) (u : Expr K) (hu : k∈u.labels) :
    k∈(rowTree n r g (some u)).labels := by
  apply fold_kept _ _ _ _ (fun x j h=>(climb_mem n r g k x j).2 (Or.inl h))
  exact List.mem_append_right _ hu

theorem row_guard {s : GuardShape} (n : Fin 11) (r : OpenRow s) (g : Coordinate s→Expr K) (k : K)
    (u : Option (Expr K)) (j : Coordinate s) (hj : k∈(g j).labels) : k∈(rowTree n r g u).labels := by
  have keep (x : Expr K) (a : Fin s.depth) (h : k∈x.labels) : k∈(rowStep n r g x a).labels := (climb_mem ..).2 (Or.inl h)
  cases j using Fin.lastCases with
  | last=>
    apply fold_kept _ _ _ _ keep
    cases u with
    | none=>simpa only [rowStart,Expr.labels,chain_labels] using hj
    | some z=>simp only [rowStart,Expr.labels,chain_labels,List.mem_append];exact Or.inl hj
  | cast j=>
    apply fold_inserted _ _ _ _ j (by simp) keep
    intro x;exact (climb_mem ..).2 (Or.inr hj)

theorem forest_guards (t : SampleTape.Fields) (k : Slot) (h : k.val<60) : k∈(forestTree t).labels := by
  have cases_slot : ∀ i : Fin 60,
      (∃j, (endSlot j).val=i.val) ∨ (∃ s j, (midSlot s j).val=i.val) ∨ ∃j,(sideSlot j).val=i.val := by decide +kernel
  have keepmid (x : Expr Slot) (s : Fin 10) := row_child s.castSucc (SampleTape.middleRow t s) (fun j=>.label (midSlot s j)) k x
  have keepout (x : Expr Slot) (j : Fin 6) (h : k∈x.labels) : k∈(outerTree t x j).labels := (at_mem ..).2 (Or.inl h)
  rcases cases_slot ⟨k.val,h⟩ with ⟨j,eq⟩|⟨s,j,eq⟩|⟨j,eq⟩
  · apply fold_kept _ _ _ _ keepout;apply fold_kept _ _ _ _ keepmid
    apply row_guard (Fin.last 10) (SampleTape.terminalRow t) _ k none j
    exact List.mem_singleton.mpr (Fin.ext eq.symm)
  · apply fold_kept _ _ _ _ keepout;apply fold_inserted _ _ _ _ s (by simp) keepmid
    intro x;apply row_guard s.castSucc (SampleTape.middleRow t s) _ k (some x) j
    exact List.mem_singleton.mpr (Fin.ext eq.symm)
  · apply fold_inserted _ _ _ _ j (by simp) keepout
    intro x;apply (at_mem ..).2;exact Or.inr (List.mem_singleton.mpr (Fin.ext eq.symm))

theorem forest_extract (h : Hash) (t : SampleTape.Fields) (p real : Wire.Decoded)
    (same : run h (forest t p)=run h (forest t real)) :
    (∀j : Slot,j.val<60 → p.nodes j=real.nodes j) ∨
      ∃c∈(forestTree t).comparisons h p.nodes real.nodes,c.hit h := by
  rw [actual_forest,actual_forest] at same
  rcases bind_tree h p.nodes real.nodes (forestTree t) same with eq|hit
  · exact Or.inl (fun j hj=>eq j (forest_guards t j hj))
  · exact Or.inr hit
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.forest_extract
