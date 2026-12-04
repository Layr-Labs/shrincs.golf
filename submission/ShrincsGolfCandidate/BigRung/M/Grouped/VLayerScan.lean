import ShrincsGolfCandidate.BigRung.M.Grouped.VLayerRetry

namespace ShrincsGolfCandidate.BigRung.M.Grouped.VLayerScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv (Reaches)
open Image (verifyImage)
open Ver.VLAYER
open Spec (LAYERS)
open VLayerRetry

private def endState (H : Hash) (i : Fin LAYERS) (s t : MachineState)
    (result : Option (Nat × List Nat)) : Prop :=
  match result with
  | none => Exit i s t
  | some (c,ds) => AtTest blocks H i s t c ∧ acceptor i (H (query s i c))=some ds

private theorem trials (H : Hash) (i : Fin LAYERS) (s : MachineState) (hs : Pre i s)
    (remaining : Nat) {n : Nat} {a t : MachineState} {k cy : Nat}
    (run : Reaches H verifyImage a t k cy [query s i n]) (ready : AtTest blocks H i s t n)
    (aligned : (n+remaining+1)%64=0) (width : remaining<64) (limit : n+remaining<2^62) :
    ∃ u j cost, Reaches H verifyImage a u j cost
      (Spec.qtrace H (Spec.search (query s i) (acceptor i) n (remaining+1))) ∧
      j≤k+201*remaining+8 ∧ cost≤cy+474*remaining+8 ∧
      endState H i s u (Spec.eval H (Spec.search (query s i) (acceptor i) n (remaining+1))) := by
  induction remaining generalizing n a t k cy with
  | zero =>
    cases answer : acceptor i (H (query s i n)) with
    | some ds =>
      refine ⟨t,k,cy,?_,by omega,by omega,?_⟩
      · simpa only [Spec.search,Spec.qtrace_ask_bind,answer,Spec.qtrace_pure] using run
      · simpa only [Spec.search,Spec.eval_ask_bind,answer,Spec.eval_pure,endState] using And.intro ready answer
    | none =>
      obtain ⟨u,ru,exit⟩ := exhaust hs ready (by omega) (by omega) answer
      refine ⟨u,k+8,cy+8,?_,by omega,by omega,?_⟩
      · simpa only [Spec.search,Spec.qtrace_ask_bind,answer,Spec.qtrace_pure,List.append_nil] using run.trans ru
      · simpa only [Spec.search,Spec.eval_ask_bind,answer,Spec.eval_pure,endState] using exit
  | succ r ih =>
    cases answer : acceptor i (H (query s i n)) with
    | some ds =>
      refine ⟨t,k,cy,?_,by omega,by omega,?_⟩
      · simpa only [Spec.search,Spec.qtrace_ask_bind,answer,Spec.qtrace_pure] using run
      · simpa only [Spec.search,Spec.eval_ask_bind,answer,Spec.eval_pure,endState] using And.intro ready answer
    | none =>
      obtain ⟨v,j,c,rv,hj,hc,hv⟩ := one_more hs ready (by omega) (by omega) answer
      obtain ⟨u,ku,cu,ru,bk,bc,post⟩ := ih rv hv (by omega) (by omega) (by omega)
      refine ⟨u,k+ku,cy+cu,?_,by omega,by omega,?_⟩
      · simpa only [Spec.search,Spec.qtrace_ask_bind,answer,List.singleton_append] using run.trans ru
      · simpa only [Spec.search,Spec.eval_ask_bind,answer] using post

theorem scan (H : Hash) (i : Fin LAYERS) (s : MachineState) (hpc : s.pc=blocks.entry)
    (hs : Pre i s) (base : ctrOf s i % 64 = 0) (bound : ctrOf s i < 2^23) :
    let tries := Spec.search (query s i) (acceptor i) (ctrOf s i) 64
    ∃ t k cy, Reaches H verifyImage s t k cy (Spec.qtrace H tries) ∧ k≤14000 ∧ cy≤31000 ∧
      match Spec.eval H tries with
      | none => Exit i s t
      | some (c,ds) => AtTest blocks H i s t c ∧ acceptor i (H (query s i c))=some ds := by
  obtain ⟨u,j,c,ru,hj,hc,ready⟩ := pre_run blocks H i s hpc hs
  obtain ⟨t,k,cy,rt,bk,bc,post⟩ := trials H i s hs 63 ru ready (by omega) (by decide) (by omega)
  exact ⟨t,k,cy,rt,by omega,by omega,post⟩

end ShrincsGolfCandidate.BigRung.M.Grouped.VLayerScan

#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.VLayerScan.scan
