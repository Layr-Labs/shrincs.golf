import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerRowTrace
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPrefix
namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign
open V3.SecFinish (queryTrace queryTrace_bind_final)
set_option maxHeartbeats 800000
set_option maxRecDepth 11000

theorem forest_allowed (h : Hash) (P : Query→Prop) (t : SampleTape.Fields) (p : Wire.Decoded)
    (calls : Allows h P (forest t p)) : (forestTree t).Allowed h p.nodes P := by
  let base:=row (Fin.last 10) (SampleTape.terminalRow t) (fun j=>p.nodes (endSlot j)) none
  let mid (x:Node129) (s:Fin 10):=row s.castSucc (SampleTape.middleRow t s) (fun j=>p.nodes (midSlot s j)) (some x)
  let outer (x:Node129) (j:Fin 6):=parent 6 0 ((Owner.initial t.2.1.1 t.2.1.2).addr/2^j.val) j.val (BitVec.ofNat 64 t.1.val) x (p.nodes (sideSlot j))
  let ns:=(List.finRange 10).reverse
  let os:=List.finRange 6
  have a:=split_allows h P base (fun x=>ns.foldlM mid x >>= fun y=>os.foldlM outer y) calls
  have b:=split_allows h P (ns.foldlM mid (run h base)) (fun y=>os.foldlM outer y) a.2
  have br : run h base=(baseTree t).value h p.nodes := row_value h p.nodes _ _ (fun j=>.label (endSlot j)) none
  have bk : (baseTree t).Allowed h p.nodes P :=
    row_allowed h p.nodes P _ _ (fun j=>.label (endSlot j)) none (fun _=>True.intro) (by simp) a.1
  have mr (x : Expr Slot) (s : Fin 10) : run h (mid (x.value h p.nodes) s)=(middleTree t x s).value h p.nodes :=
    row_value h p.nodes _ _ (fun j=>.label (midSlot s j)) (some x)
  have mk (x : Expr Slot) (s : Fin 10) (owned : x.Allowed h p.nodes P) (clear : Allows h P (mid (x.value h p.nodes) s)) :
      (middleTree t x s).Allowed h p.nodes P :=
    row_allowed h p.nodes P _ _ (fun j=>.label (midSlot s j)) (some x) (fun _=>True.intro)
      (by intro u eq;cases eq;exact owned) clear
  have orr (x : Expr Slot) (j : Fin 6) : run h (outer (x.value h p.nodes) j)=(outerTree t x j).value h p.nodes :=
    join_value h p.nodes _ _ _ _ _ x (.label (sideSlot j))
  have ork (x : Expr Slot) (j : Fin 6) (owned : x.Allowed h p.nodes P) (clear : Allows h P (outer (x.value h p.nodes) j)) :
      (outerTree t x j).Allowed h p.nodes P :=
    join_allowed h p.nodes P _ _ _ _ _ x (.label (sideSlot j)) owned True.intro clear
  rw [br] at b
  have joined:=fold_allowed h p.nodes P ns (baseTree t) mid (middleTree t) mr mk bk b.1
  rw [fold_realize h p.nodes ns (baseTree t) mid (middleTree t) mr] at b
  exact fold_allowed h p.nodes P os _ outer (outerTree t) orr ork joined b.2

def genuine (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded) : Wire.Decoded :=
  {p with
    nodes:=fun k=>(run h (forestSign sk t)).2.getD k.val zero
    canonical:=by
      intro k narrow
      have len:=(forest_replays h sk t).1
      by_cases supplied : k.val<(run h (forestSign sk t)).2.length
      · exact (initial_prefix h sk t).narrow k supplied narrow
      · rw [List.getD_eq_default _ _ (by omega)];rfl}

theorem genuine_root (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded) :
    run h (forest t (genuine h sk t p))=(run h (forestSign sk t)).1 := by
  apply (forest_replays h sk t).2
  intro k
  simp only [atSlot,extend,dif_pos (show k.val<180 by omega),genuine]

/-- Every alleged lower mismatch occurs at the projection selected by its real verifier call.
The comparison's right input belongs to the actual secret-key opening of this same challenge. -/
theorem real_lower_extract (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (p : Wire.Decoded)
    (same : run h (forest t p)=(run h (forestSign sk t)).1) :
    (∀ j : Slot,j.val<60→p.nodes j=(run h (forestSign sk t)).2.getD j.val zero) ∨
    ∃ c∈(forestTree t).comparisons h p.nodes (genuine h sk t p).nodes,
      c.left∈queryTrace h (forest t p) ∧ c.right∈queryTrace h (forest t (genuine h sk t p)) ∧ c.hit h := by
  rcases forest_extract h t p (genuine h sk t p) (same.trans (genuine_root ..).symm) with equal|⟨c,m,hit⟩
  · exact Or.inl equal
  · refine Or.inr ⟨c,m,comparison_allowed h _ _ _ _ (forest_allowed h _ t p (fun _ i=>i)) _ m,?_,hit⟩
    have rev (e : Expr Slot) (x y : Slot→Node129) (a : Comparison) (ha : a∈e.comparisons h x y) :
        (⟨a.short,a.right,a.left⟩:Comparison)∈e.comparisons h y x := by
      induction e with
      | label k=>simp only [Expr.comparisons,List.not_mem_nil] at ha
      | single f b ih=>
        rcases List.mem_append.mp ha with one|two
        · exact List.mem_append_left _ (ih one)
        · rw [List.mem_singleton] at two;subst a;exact List.mem_append_right _ (List.mem_singleton_self _)
      | join f b d ih id=>
        rcases List.mem_append.mp ha with ab|two
        · rcases List.mem_append.mp ab with one|one
          · exact List.mem_append_left _ (List.mem_append_left _ (ih one))
          · exact List.mem_append_left _ (List.mem_append_right _ (id one))
        · rw [List.mem_singleton] at two;subst a;exact List.mem_append_right _ (List.mem_singleton_self _)
    exact comparison_allowed h _ _ _ _ (forest_allowed h _ t (genuine h sk t p) (fun _ i=>i)) _ (rev (forestTree t) _ _ c m)
end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.real_lower_extract
