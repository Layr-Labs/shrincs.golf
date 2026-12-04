import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtTyped
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtFields
namespace ShrincsGolfCandidate.Sparse2928.SignHtMeaning
open ShrincsGolf RiscvZkvm.Rv64 V3 Requests PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
theorem auth_length (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word) (target start n:Nat):
    (auth h sk l tree target start n).length=n:=by
  induction n generalizing start with
  | zero=>simp [auth]
  | succ n ih=>simp only [auth,List.length_cons,ih]
theorem auth_at (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word) (target start n index:Nat) (hi:index<n):
    (auth h sk l tree target start n).getD index zero=Frames.asWide (row h sk l tree (start+index) ((target/2^(start+index))^^^1)):=by
  induction n generalizing start index with
  | zero=>omega
  | succ n ih=>
    cases index with
    | zero=>simp [auth,List.getD]
    | succ k=>
      simp only [auth,List.getD_cons_succ]
      rw [ih (start+1) k (by omega),show start+1+k=start+(k+1) by omega]

theorem opening_at (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word) (target:Fin 1024) (ds:Fin (htL l)→Fin 71) (hi:target.val<htN l)
    (j:Fin (htL l)):
    (run h (htTree sk l target.val tree (fun d=>(ds d).val))).2.getD j.val zero=chainOpen h sk l tree target.val (fun d=>(ds d).val) j:=by
  rw [result h sk l tree target.val _ ((SignHtResult.physical l).2.2.2.1▸hi)]
  change (List.ofFn _++_).getD j.val zero=_
  rw [List.getD_append _ _ _ _ (by simpa using j.isLt)];simp [List.getD_eq_getElem?_getD,j.isLt]
theorem sibling_at (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word) (target:Fin 1024) (ds:Fin (htL l)→Fin 71) (hi:target.val<htN l)
    (j:Fin 10) (hj:j.val<htH l):
    (run h (htTree sk l target.val tree (fun d=>(ds d).val))).2.getD (htL l+j.val) zero=
      Frames.asWide (row h sk l tree j.val (SignHtAuth.sibling target j)):=by
  rw [result h sk l tree target.val _ ((SignHtResult.physical l).2.2.2.1▸hi)]
  change (List.ofFn _++_).getD _ zero=_
  rw [List.getD_append_right _ _ _ _ (by simp)];simp only [List.length_ofFn,Nat.add_sub_cancel_left]
  exact auth_at h sk l tree target.val 0 (htH l) j.val hj |>.trans (by rw [Nat.zero_add];rfl)
end ShrincsGolfCandidate.Sparse2928.SignHtMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtMeaning.sibling_at
