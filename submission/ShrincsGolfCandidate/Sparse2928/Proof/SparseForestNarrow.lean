import ShrincsGolfCandidate.Sparse2928.Proof.SparseTopRoot
import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestRounds

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 500000

theorem bottom_level_narrow (h : Hash) (r : OpenRow middleShape) (who : Nat) (acc : Table × List Label) (k : Nat) :
    Narrow ((run h (guardLevel (0 : Fin 11) r who acc ⟨0,by decide⟩)).1 k) := by
  simp only [run,guardLevel,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
  unfold extend
  split
  · apply parent_narrow; exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  · rfl

theorem bottom_owner_narrow (h : Hash) (sk : SecretKey) (r : OpenRow middleShape) (who : Nat) (next : Option Table) :
    Narrow (run h (guardedRow sk 0 r who next)).1 := by
  simp only [run,guardedRow,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
  have hh : ∃ pre : List (Fin middleShape.depth), (List.finRange middleShape.depth).reverse=pre++[⟨0,by decide⟩] := by
    change ∃ pre : List (Fin 4), (List.finRange 4).reverse=pre++[0]
    exact ⟨_,by rw [List.finRange_succ,List.reverse_cons]⟩
  obtain ⟨pre,hh⟩:=hh
  rw [hh]
  simp only [List.foldlM_append,evalWithAnswerFn_bind,List.foldlM_cons,List.foldlM_nil,
    evalWithAnswerFn_pure]
  apply bottom_level_narrow

theorem middle_zero_narrow (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (acc : Table × List Label) (k : Nat) :
    Narrow ((run h (forestMiddle sk t acc 0)).1 k) := by
  simp only [run,forestMiddle,owners,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
  change Narrow (extend zero (n:=64) (fun j=>(run h (guardedRow sk 0 (SampleTape.middleRow t 0) j.val (some acc.1))).1) k)
  unfold extend;split
  · apply bottom_owner_narrow
  · rfl

theorem forest_auth_narrow (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (j : Nat) :
    Narrow ((run h (forestSign sk t)).2.getD (54+j) zero) := by
  let term:=run h (owners sk (Fin.last 10) (SampleTape.terminalRow t) 256 none)
  let full:=run h ((List.finRange 10).reverse.foldlM (forestMiddle sk t) term)
  let addr:=BitVec.ofNat 64 t.1.val
  let ix:=(Owner.initial t.2.1.1 t.2.1.2).addr
  have all_narrow (k : Nat) : Narrow (full.1 k) := by
    unfold full
    rw [List.finRange_succ]
    simp only [List.reverse_cons,List.foldlM_append,run,evalWithAnswerFn_bind,List.foldlM_cons,List.foldlM_nil,
      evalWithAnswerFn_pure]
    apply middle_zero_narrow
  let args:=merkle 6 0 addr 0 6 ix full.1
  have ok:=merkle_narrow h 6 0 addr 0 6 ix full.1 (Or.inr rfl) all_narrow
  have tr:=owner_check h sk (Fin.last 10) (SampleTape.terminalRow t) 256 (Owner.addr_lt _) none
  have se:=middle_rounds h sk t 10 (by decide) term
  obtain ⟨more,sz,pr,_⟩:=se
  rw [stages_all] at pr
  change full.2=term.2++more at pr
  have lt : term.2.length=4:=tr.1
  have sz' : full.2.length=54 := by rw [pr,List.length_append,sz,lt]
  have out : (run h (forestSign sk t)).2=full.2++(run h args).2 := by
    simp only [run,forestSign,evalWithAnswerFn_bind,evalWithAnswerFn_pure]
    rfl
  rw [out,List.getD_append_right _ _ _ _ (by omega),sz',Nat.add_sub_cancel_left]
  by_cases small : j<(run h args).2.length
  · rw [List.getD_eq_getElem _ _ small]; exact ok.2 _ (List.getElem_mem small)
  · rw [List.getD_eq_default _ _ (by omega)];rfl

end ShrincsGolfCandidate.Sparse2928.PublicSign
