import ShrincsGolfCandidate.BigRung.M.Ver.VTreeRow

namespace ShrincsGolfCandidate.BigRung.M.Ver.VTREE

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

def Table (src : MachineState) (g : ℕ) (ws : List Row) := ∀ j (hj : j < ws.length), Encoded src (g+j) ws[j]

theorem groups {image : Image} (B : Blocks image) (H : Hash) (d : Input) (ws : List Row) (vals : List (BitVec 129))
    {xs g u s} (h : Head d xs g u s) (pc : s.pc = (if g = 7 then B.entry+348 else B.entry+80))
    (hg : g+ws.length = 7) (hu : u+(ws.map used).sum ≤ 22) (tab : Table d.src g ws)
    (val : ∀ j < (ws.map used).sum, vals.getD j 0 = value d.src d.tree (u+j)) :
    ∃ t, Reaches H image s t (ws.map rowK).sum (ws.map rowC).sum (Spec.qtrace H (forestActs d g ws vals)) ∧
      t.pc = B.entry+348 ∧ Head d (xs ++ Spec.eval H (forestActs d g ws vals)) 7 (u+(ws.map used).sum) t := by
  induction ws generalizing xs g u s vals with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hg; subst g
    refine ⟨s,Reaches.refl s,by simpa using pc,?_⟩
    simpa only [forestActs,List.map_nil,Spec.groupsFromSig,Spec.eval_pure,List.append_nil,List.sum_nil,Nat.add_zero] using h
  | cons w ws ih =>
    simp only [List.length_cons] at hg
    simp only [List.map_cons,List.sum_cons] at hu val
    have headpc : s.pc = B.entry+80 := by simpa [show g ≠ 7 by omega] using pc
    obtain ⟨j,rJ,pcJ,hj⟩ := row B H d w vals h headpc (by omega) (by omega) (tab 0 (by simp))
      (fun i hi => val i (by omega))
    have next : Table d.src (g+1) ws := by
      intro i hi; have atRow := tab (i+1) (by simp; omega)
      change Encoded d.src (g+(i+1)) ws[i] at atRow
      rwa [show g+1+i = g+(i+1) by omega]
    have remaining (k : ℕ) (hk : k < (ws.map used).sum) : (vals.drop (used w)).getD k 0 = value d.src d.tree ((u+used w)+k) := by
      rw [Nat.add_assoc,← val (used w+k) (by omega)]; simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
    obtain ⟨t,rT,pcT,ht⟩ := ih (vals.drop (used w)) hj pcJ (by omega) (by omega) next remaining
    refine ⟨t,(rJ.trans rT).of_eq rfl rfl ?_,pcT,?_⟩
    · simp only [forest_cons,Spec.qtrace_bind,Spec.eval_bind,Spec.qtrace_pure,List.append_nil]
    · simpa only [forest_cons,Spec.eval_bind,Spec.eval_pure,List.map_cons,List.sum_cons,List.append_assoc,List.singleton_append,Nat.add_assoc] using ht

def codeRows (rho : ℕ) : List Row := List.ofFn (Dig.UNRANK.cw rho).val

theorem codeWord (rho : ℕ) (hr : rho < Spec.CODEWORDS) : (codeRows rho).map Spec.groupWOf = Spec.frozen.unrankCodeword rho := by
  rw [Spec.unrankCodeword_bridge rho hr,codeRows,List.map_ofFn]; simp only [Dig.UNRANK.cw,Nat.mod_eq_of_lt hr,Function.comp_def]

theorem codeTotals (rho : ℕ) : ((codeRows rho).map used).sum = 11 ∧ ((codeRows rho).map rowK).sum = 2362 ∧
    ((codeRows rho).map rowC).sum = 17713 := by
  let w := (Dig.UNRANK.cw rho).val
  obtain ⟨hh,hd⟩ := (Dig.UNRANK.cw rho).property
  change (Finset.univ.filter (fun i => (w i).isRight)).card = 5 at hh
  change (∑ i, (w i).hdist) = 25 at hd
  have hr : ∑ i, revealed (w i) = 2 := by
    have sh : (∑ i, if (w i).isRight then 1 else 0 : ℕ) = 5 := (Finset.sum_boole _ _).trans hh
    have each (i) : revealed (w i) + (if (w i).isRight then 1 else 0) = 1 := by unfold revealed; split <;> simp_all only [↓reduceIte]
    have both := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => each i)
    rw [Finset.sum_add_distrib,sh,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at both
    change (∑ i, revealed (w i))+5 = 7 at both; omega
  change ((List.ofFn w).map used).sum = _ ∧ ((List.ofFn w).map rowK).sum = _ ∧ ((List.ofFn w).map rowC).sum = _
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,used,rowK,rowC,Finset.sum_add_distrib,← Finset.mul_sum,
    hd,hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin]; decide

end ShrincsGolfCandidate.BigRung.M.Ver.VTREE

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.groups
#print axioms ShrincsGolfCandidate.BigRung.M.Ver.VTREE.codeTotals
