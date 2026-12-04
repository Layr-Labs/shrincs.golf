import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerAppend
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWorkDirect
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf OracleComp RiscvZkvm.Rv64 V3 Requests PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 650000
set_option maxRecDepth 14000
abbrev cost {α:Type}(b:Bool)(h:Hash)(p:M α):Nat:=SignCost.cost (KeygenCost.weight b) h p
def treeWeight (b:Bool)(l:Fin 4):Nat:=if b then SignHtResult.blocks l else SignHtResult.calls l

theorem treeCost (b:Bool)(h:Hash)(sk:SecretKey)(l:Fin 4)(i:Nat)(a:Word)(d:Fin (htL l)→Nat):
    cost b h (htTree sk l i a d)=treeWeight b l:=by
  exact (SignCost.exact_cost h (SignCost.tree_exact b sk l i a d)).trans (by clear * - b l;revert b l;decide +kernel)

noncomputable abbrev search (l:Fin 4)(p:Position)(acc:Acc):=
  SignWotsSearch.publicSearch l (coord p l) (address p l) acc.current (SignWotsCall.cap l) 0
noncomputable def finish (sk:SecretKey) (l:Fin 4) (p:Position) (acc:Acc) : Option (Nat×(Fin (htL l)→Nat))→M (Option Acc)
  | none=>pure none
  | some (n,d)=>do
    let y←htTree sk l (inner p l) (address p l) d
    pure (some (joined acc l n y))

theorem expand (sk:SecretKey)(l:Fin 4)(p:Position)(a:Acc):
    upperSign sk p l a = search l p a >>= finish sk l p a:=by
  unfold upperSign search SignWotsSearch.publicSearch SignWotsAttempt.q
  rw [coord_val];dsimp only
  apply congrArg (fun f=>PublicSign.search (fun c=>_root_.Sparse2928.wordQ l (inner p l) c (address p l) (flatten a.current)) (readDigits l) (SignWotsCall.cap l) 0 >>= f)
  funext x;cases x with
  | none=>rfl
  | some nd=>rcases nd with ⟨n,d⟩;unfold finish
             apply congrArg (fun f=>htTree sk l (inner p l) (address p l) d >>= f)
             funext z;cases z;rfl

theorem searchCost (b:Bool)(h:Hash)(l:Fin 4)(p:Position)(a:Acc):
    cost b h (search l p a)=Spec.hashCalls h (search l p a):=by
  change cost b h (PublicSign.search _ _ _ _)=cost false h (PublicSign.search _ _ _ _)
  unfold cost
  rw [SignCost.search_trials h b _ _ (fun _=>by cases b <;> rfl),SignCost.search_trials h false _ _ (fun _=>rfl)]

theorem bindCost {α β:Type}(b:Bool)(h:Hash)(m:M α)(f:α→M β):
    cost b h (m >>= f)=cost b h m+cost b h (f (run h m)):=SignCost.bind_cost _ _ _ _
theorem declined (h:Hash)(sk:SecretKey)(l:Fin 4)(p:Position)(a:Acc)(out:run h (search l p a)=none):
    run h (upperSign sk p l a)=none ∧ ∀ b,cost b h (upperSign sk p l a)=Spec.hashCalls h (search l p a):=by
  rw [expand];constructor
  · simp only [run,evalWithAnswerFn_bind];change run h (finish sk l p a (run h (search l p a)))=_;rw [out];rfl
  · intro b;rw [bindCost,searchCost];change _+cost b h (finish sk l p a (run h (search l p a)))=_;rw [out];rfl

theorem accepted (h:Hash)(sk:SecretKey)(l:Fin 4)(p:Position)(a:Acc)(n:Nat)(ds:Fin (htL l)→Nat)(out:run h (search l p a)=some (n,ds)):
    let y:=run h (htTree sk l (inner p l) (address p l) ds)
    run h (upperSign sk p l a)=some (joined a l n y) ∧
      (∀ b,cost b h (upperSign sk p l a)=Spec.hashCalls h (search l p a)+treeWeight b l) ∧
      n<SignWotsCall.cap l ∧ ∀ j,ds j<htW l:=by
  intro y
  have hit:=PublicSign.found h _ _ _ _ _ _ out
  obtain ⟨_,lim,choice⟩:=hit
  have ok:∀ j,ds j<htW l:=by
    unfold readDigits at choice;dsimp only at choice;split at choice
    · cases choice;exact extractDigit_lt_w l _ _
    · contradiction
  rw [expand];refine ⟨?_,?_,by simpa using lim,ok⟩
  · simp only [run,evalWithAnswerFn_bind];change run h (finish sk l p a (run h (search l p a)))=_;rw [out]
    simp only [finish,run,evalWithAnswerFn_bind,evalWithAnswerFn_pure];rfl
  · intro b;rw [bindCost,searchCost];change _+cost b h (finish sk l p a (run h (search l p a)))=_;rw [out]
    unfold finish;rw [bindCost,treeCost];rfl
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.accepted
