import ShrincsGolfCandidate.BigRung.M.Grouped.VLayerAccept
namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv (Reaches read128)
open Image (verifyImage)
open Ver.VLAYER
open Spec (LAYERS)
open VLayerRetry

theorem vlayer_of_scan (H : Hash) (i : Fin LAYERS) (s : MachineState) (hs : Pre i s)
    (scanned : let tries := Spec.search (query s i) (acceptor i) (ctrOf s i) 106
      ∃ t k cy, Reaches H verifyImage s t k cy (Spec.qtrace H tries) ∧ k≤22000 ∧ cy≤53000 ∧
        match Spec.eval H tries with
        | none => Exit i s t
        | some (c,ds) => AtTest blocks H i s t c ∧ acceptor i (H (query s i c))=some ds) :
    ∃ t k cy, Reaches H verifyImage s t k cy (Spec.qtrace H (vlayerProg s i)) ∧
      k≤30000 ∧ cy≤118000 ∧ t.pc=s.getReg .x1 ∧ VLayerPost H i s t := by
  let tries := Spec.search (query s i) (acceptor i) (ctrOf s i) 106
  let continuation (z : Option (Nat × List Nat)) : Spec.Prog (Option (Nat × BitVec 128)) :=
    match z with
    | none => pure none
    | some (c,ds) => do
      let n ← rootProg s i ds
      pure (some (c,n))
  have layout : vlayerProg s i = (tries >>= continuation) := rfl
  obtain ⟨t,k,cy,rt,hk,hc,post⟩ := scanned
  change (match Spec.eval H tries with
    | none => Exit i s t
    | some (c,ds) => AtTest blocks H i s t c ∧ acceptor i (H (query s i c))=some ds) at post
  cases result : Spec.eval H tries with
  | none =>
    rw [result] at post
    have q : Spec.qtrace H (vlayerProg s i) = Spec.qtrace H tries := by
      rw [layout,Spec.qtrace_bind,result]; simp only [continuation,Spec.qtrace_pure,List.append_nil]
    have e : Spec.eval H (vlayerProg s i)=none := by rw [layout,Spec.eval_bind,result]; rfl
    exact ⟨t,k,cy,rt.of_eq rfl rfl q.symm,by omega,by omega,post.pc,
      by rw [e]; exact post.res,by intro c n bad; rw [e] at bad; contradiction,
      post.frame,post.z176,post.z184,post.regs⟩
  | some pair =>
    obtain ⟨c,ds⟩ := pair
    rw [result] at post
    obtain ⟨v,k',cy',rv,hk',hc',done⟩ := accepted hs post.1 post.2
    have q : Spec.qtrace H (vlayerProg s i) =
        Spec.qtrace H tries ++ Spec.qtrace H (rootProg s i ds) := by
      rw [layout,Spec.qtrace_bind,result]
      simp only [continuation,Spec.qtrace_bind,Spec.qtrace_pure,List.append_nil]
    have e : Spec.eval H (vlayerProg s i) = some (c,Spec.eval H (rootProg s i ds)) := by
      rw [layout,Spec.eval_bind,result]
      simp only [continuation,Spec.eval_bind,Spec.eval_pure]
    refine ⟨v,_,_,(rt.trans rv).of_eq rfl rfl q.symm,by omega,by omega,done.pc,
      by rw [e]; exact done.res,?_,done.frame,done.z176,done.z184,done.regs⟩
    intro cc n hn
    rw [e] at hn
    cases hn; exact done.node
end ShrincsGolfCandidate.BigRung.M.Grouped
