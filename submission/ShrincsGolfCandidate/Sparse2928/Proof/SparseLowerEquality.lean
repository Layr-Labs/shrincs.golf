import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerGuarded

namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
open V3.SecFinish (queryTrace)
set_option maxHeartbeats 140000
set_option maxRecDepth 8500
variable {K : Type}

/-- Reversing a clear authenticated path recovers each transmitted value. -/
theorem guarded_labels (h : Hash) (v real : K→Node129) (scope : K→Prop) (calls : List Query) (e : Expr K)
    (clear : Guarded h v real scope calls e) (trace : e.Allowed h v (·∈calls))
    (root : e.value h v=e.value h real) : ∀ k∈e.labels,v k=real k := by
  induction e with
  | label a=>intro k m;rw [show k=a from List.mem_singleton.mp m];exact root
  | single f child ih=>
    let g:=Gate.single f child
    have childEq:=(clear g (List.mem_cons_self ..) trace.2 root child (List.mem_singleton_self _)).1
    exact ih (fun g m=>clear g (List.mem_cons_of_mem _ m)) trace.1 childEq
  | join f left right il ir=>
    let g:=Gate.join f left right
    have both:=clear g (List.mem_cons_self ..) trace.2.2 root
    have l:=(both left (List.mem_cons_self ..)).1
    have r:=(both right (List.mem_cons_of_mem _ (List.mem_singleton_self _))).1
    intro k m
    rcases List.mem_append.mp m with lm|rm
    · exact il (fun g m=>clear g (List.mem_cons_of_mem _ (List.mem_append_left _ m))) trace.1 l k lm
    · exact ir (fun g m=>clear g (List.mem_cons_of_mem _ (List.mem_append_right _ m))) trace.2.1 r k rm

theorem clear_lower_bytes (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded)
    (scope : Slot→Prop) (calls : List Query) (same : run h (forest t p)=(run h (forestSign sk t)).1)
    (inside : ∀ q∈queryTrace h (forest t p),q∈calls)
    (clear : Guarded h p.nodes (genuine h sk t p).nodes scope calls (forestTree t)) :
    ∀ j : Slot,j.val<60 → p.nodes j=(run h (forestSign sk t)).2.getD j.val zero := by
  have root:=same.trans (genuine_root h sk t p).symm
  rw [actual_forest,actual_forest] at root
  have all:=guarded_labels h p.nodes (genuine h sk t p).nodes scope calls (forestTree t)
    clear (forest_allowed h _ t p inside) root
  exact fun j size=>all j (forest_guards t j size)

end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.clear_lower_bytes
