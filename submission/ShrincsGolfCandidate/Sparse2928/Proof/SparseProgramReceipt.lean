import ShrincsGolfCandidate.Sparse2928.Proof.SparseActualLifetime
namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist PublicVerify
open scoped ENNReal

theorem order_of_prefix (left : List (Fin 4)) (l : Fin 4) (right : List (Fin 4))
    (eq : List.finRange 4=left++l::right) : left=visited l.val (by omega) := by
  have sz := congrArg List.length eq
  simp only [List.length_finRange,List.length_cons,List.length_append] at sz
  have bound : left.length<(List.finRange 4).length := by rw [List.length_finRange];omega
  have atIndex := congrArg (fun xs : List (Fin 4)=>xs[left.length]?) eq
  simp only [List.getElem?_eq_getElem bound,List.getElem_finRange,List.getElem?_append_right (le_refl left.length),
    Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at atIndex
  have number : left.length=l.val := congrArg Fin.val atIndex
  have before:=congrArg (List.take left.length) eq
  rw [List.take_left] at before
  have small : (List.finRange 4).take l.val=visited l.val (by omega) := by fin_cases l <;> rfl
  calc left=(List.finRange 4).take left.length := before.symm
       _=(List.finRange 4).take l.val := congrArg (fun n=>(List.finRange 4).take n) number
       _=visited l.val (by omega) := small

theorem actual_before (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (left : List (Fin 4)) (l : Fin 4)
    (right : List (Fin 4)) (eq : List.finRange 4=left++l::right) (a : Acc)
    (reached : run h (left.foldlM (step sk t.1) (some
      ⟨(run h (forestSign sk t)).1,(run h (forestSign sk t)).2,fun _=>0⟩))=some a) :
    flatten a.current=roots (_root_.Sparse2928.residual h) sk l (_root_.Sparse2928.layerIndex l t.1) := by
  rw [order_of_prefix left l right eq] at reached
  exact before_root h sk t l a reached

theorem whole_key (sk : SecretKey) :
    Pr[fun F => ∃ m, ¬ ∃ w, run (_root_.Sparse2928.extend ∅ F) (sign sk m)=some w ∧
      run (_root_.Sparse2928.extend ∅ F) (verify m (run (_root_.Sparse2928.extend ∅ F) (PublicKeygen.keygen sk)) w)=some ()
      | _root_.Sparse2928.drawTable] ≤ FAILURE := by
  refine (probEvent_mono (q:=fun F=>∃ m,run (_root_.Sparse2928.extend ∅ F) (sign sk m)=none) ?_).trans (all_messages sk)
  intro f _
  rintro ⟨m,miss⟩
  refine ⟨m,?_⟩
  cases e : run (_root_.Sparse2928.extend ∅ f) (sign sk m) with
  | none => rfl
  | some w => exact False.elim (miss ⟨w,e,sign_verified _ _ _ _ e⟩)

end ShrincsGolfCandidate.Sparse2928.PublicSign
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.whole_key
