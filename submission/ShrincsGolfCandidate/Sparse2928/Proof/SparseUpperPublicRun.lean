import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperCovered

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SecCodec V3.SparseBlindGame PublicSign PublicVerify
open V3.SecFinish (queryTrace)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 750000
set_option maxRecDepth 8000

theorem fixed_supported {α : Type} (g : V3.BlindCore.Table Site) (residual : Hash)
    (p : OracleComp (V3.BlindCore.Blind Site) α) (s : V3.BlindCore.Record Site × Bool)
    (out : α × (V3.BlindCore.Record Site × Bool))
    (ran : out∈support ((simulateQ (V3.BlindCore.fixedMonitor g residual) p).run s)) :
    out.1∈support p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    have eq : out=(x,s):=by simpa only [simulateQ_pure,StateT.run_pure,mem_support_pure_iff] using ran
    rw [eq];simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind,mem_support_bind_iff] at ran
    obtain ⟨⟨val,st⟩,_,rest⟩:=ran
    rw [mem_support_bind_iff]
    exact ⟨val,by simp,ih val st rest⟩

noncomputable def publicHash {α : Type} (hi : HighTable Site) (p : M α) :
    State Site → OracleComp (V3.BlindCore.Blind Site) (α×State Site) :=
  OracleComp.construct (fun x s=>pure (x,s)) (fun q _ rec s=>do
    let (y,s')←request registered hi q s
    rec y s') p

theorem publicHash_eq_compile {α : Type} (hi : HighTable Site) (p : M α) (s : State Site) :
    publicHash hi p s=compile registered hi (liftM p : OracleComp World α) s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a=>rfl
  | query_bind q k ih=>
    rw [liftM_bind]
    change publicHash hi ((liftM (HashSpec.query q) : M _) >>= k) s =
      compile registered hi ((liftM (World.query (.inr q)) : OracleComp World _) >>=
        fun v=>liftM (k v)) s
    simp only [publicHash,construct_query_bind,compile]
    exact congrArg (fun f=>request registered hi q s >>= f) (funext (fun v=>ih v.1 v.2))

/-- All hash calls along a deterministic public execution respect the registered
    labels on a clear blind run. This includes arbitrary proposed verifier inputs. -/
theorem clear_hash_run {α : Type} (g : V3.BlindCore.Table Site) (hi : HighTable Site) (r : Hash)
    (hist : List Issued) (p : M α) (s : State Site) (valid : Coherent registered g r s)
    (sync : Synchronized s.seen hist) (bad : Bool)
    (out : (α×State Site)×(V3.BlindCore.Record Site×Bool))
    (ran : out∈support ((simulateQ (V3.BlindCore.fixedMonitor g r) (publicHash hi p s)).run (s.seen,bad)))
    (clear : out.2.2=false) :
    let h:=reference registered g hi r
    out.1.1=run h p ∧ Coherent registered g r out.1.2 ∧ Synchronized out.1.2.seen hist ∧
      Guarded h g hist (queryTrace h p) := by
  let h:=reference registered g hi r
  induction p using OracleComp.inductionOn generalizing s bad with
  | pure x =>
    have eq : out=((x,s),s.seen,bad) := by
      simpa only [publicHash,construct_pure,simulateQ_pure,StateT.run_pure,mem_support_pure_iff] using ran
    rw [eq]
    exact ⟨rfl,valid,sync,fun _ _ mem=>False.elim (List.not_mem_nil mem)⟩
  | query_bind q k ih =>
    simp only [publicHash,construct_query_bind,simulateQ_bind,StateT.run_bind,mem_support_bind_iff] at ran
    obtain ⟨mid,first,rest⟩:=ran
    have sticky:mid.2.2=false := by
      cases flag:mid.2.2 with
      | false=>rfl
      | true=>
        have state : mid.2=(mid.2.1,true):=Prod.ext rfl flag
        rw [state] at rest
        exact False.elim (Bool.noConfusion (clear.symm.trans (flag_sticky g r (publicHash hi (k mid.1.1) mid.1.2) _ out rest)))
    obtain ⟨_,val,record,coherent,_⟩:=request_agrees registered g hi r q s bad valid mid first sticky
    have state : mid.2=(mid.1.2.seen,false):=Prod.ext record sticky
    rw [state] at rest
    have remaining:=ih mid.1.1 mid.1.2 coherent
      (request_synchronized hi q s hist sync mid.1 (fixed_supported g r _ _ mid first)) false rest
    obtain ⟨answer,valid',sync',tail⟩:=remaining
    change mid.1.1=h q at val
    rw [val] at answer tail
    refine ⟨?_,valid',sync',?_⟩
    · exact answer
    · intro a ok mem hit
      change a.query∈q::queryTrace h (k (h q)) at mem
      rcases List.mem_cons.mp mem with eq|m
      · subst q
        exact guarded_request g hi r hist a ok s bad valid sync mid first sticky hit
      · exact tail a ok m hit

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.clear_hash_run
