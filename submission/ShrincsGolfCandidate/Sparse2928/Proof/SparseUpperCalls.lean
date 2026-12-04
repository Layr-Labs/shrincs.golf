import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperPublic
import ShrincsGolfCandidate.V3.SecFinishTransfer

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
open V3.SecFinish (queryTrace queryTrace_bind_final)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

theorem trace_query (h : Hash) (q : Query) : queryTrace h (V3.Spec.queryH q)=[q] := rfl

theorem chain_calls (h : Hash) (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32)
    (n k : Nat) (x real : Node129) :
    (chainTrace h l t i j k x real n).map Prod.fst=queryTrace h (walk 0 l i j t k x n) := by
  induction n generalizing k x real with
  | zero => rfl
  | succ n ih =>
    rw [walk,queryTrace_bind_final]
    simp only [chainTrace,List.map_cons,trace_query,eval_queryH,List.singleton_append]
    rw [ih]

theorem gather_calls {α : Type} (h : Hash) (n : Nat) (f : Fin n → M α) (j : Fin n) (q : Query)
    (found : q∈queryTrace h (f j)) : q∈queryTrace h (gather n f) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [gather,queryTrace_bind_final]
    rcases Fin.eq_zero_or_eq_succ j with rfl|⟨k,rfl⟩
    · exact List.mem_append_left _ found
    · apply List.mem_append_right
      rw [queryTrace_bind_final]
      exact List.mem_append_left _ (ih (fun u=>f u.succ) k found)

def pathProgram (l : Fin 4) (t : Word) (i lev : Nat) (x : Node129) : List Node129 → M Node129
  | [] => pure x
  | s::ss => do
    let y ← parent 2 l i lev t x s
    pathProgram l t (i/2) (lev+1) y ss

theorem parent_call (h : Hash) (l : Fin 4) (t : Word) (i lev : Nat) (x sib : Node129) :
    queryTrace h (parent 2 l i lev t x sib)=[pairQuery l t i lev x sib] := by
  simp only [parent,pairQuery,queryTrace_bind_final,trace_query,List.singleton_append]
  rfl

theorem path_calls (h : Hash) (l : Fin 4) (t : Word) (i lev : Nat) (x real : Node129)
    (sides : List (Node129×Node129)) :
    (pathTrace h l t i lev x real sides).map Prod.fst=queryTrace h (pathProgram l t i lev x (sides.map Prod.fst)) := by
  induction sides generalizing i lev x real with
  | nil=>rfl
  | cons s ss ih=>
    simp only [pathTrace,List.map_cons,pathProgram,queryTrace_bind_final,parent_call,List.singleton_append]
    have re:=pair_eval h l t i lev x s.1
    change evalWithAnswerFn h (parent 2 l i lev t x s.1)=_ at re
    rw [re,ih]

theorem auth_program (l : Fin 4) (t : Word) (n i lev : Nat) (x : Node129) (f : Fin n→Node129) :
    (List.finRange n).foldlM (fun cur j=>parent 2 l (i/2^j.val) (lev+j.val) t cur (f j)) x =
      pathProgram l t i lev x (List.ofFn f) := by
  induction n generalizing i lev x with
  | zero=>rfl
  | succ n ih =>
    simp only [List.finRange_succ,List.foldlM_cons,List.foldlM_map,List.ofFn_succ,pathProgram,
      Fin.val_zero,pow_zero,Nat.div_one,Nat.add_zero]
    apply congrArg (fun tail=>parent 2 l i lev t x (f 0) >>= tail)
    funext cur
    have e:=ih (i/2) (lev+1) cur (fun j=>f j.succ)
    simpa only [Function.comp_apply,Fin.val_succ,Nat.div_div_eq_div_mul,pow_succ',
      Nat.add_right_comm lev 1,Nat.add_assoc] using e

def chainProgram (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (a : Opening l) : M (Fin (htL l)→Node129) :=
  gather (htL l) fun j=>walk 0 l i j.val t (htW l-1-d j) (a.values j) (d j)

theorem chains_eval (h : Hash) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (a : Opening l) :
    run h (chainProgram l t i d a)=ends h l t i d a := by
  simp only [run,chainProgram,PublicKeygen.eval_gather,eval_walk]
  rfl

def bodyCalls (h : Hash) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (a : Opening l) : List Query :=
  queryTrace h (chainProgram l t i d a) ++
    Frames.leafRequest l i t (ends h l t i d a) :: queryTrace h (pathProgram l t i 0 (leafValue h l t i d a) (List.ofFn a.path))

def authentication (l : Fin 4) (t : Word) (i : Nat) (a : Opening l) (x : Node129) :=
  (List.finRange (htH l)).foldlM (fun z j=>parent 2 l (i/2^j.val) j.val t z (a.path j)) x

theorem authentication_program (l : Fin 4) (t : Word) (i : Nat) (a : Opening l) (x : Node129) :
    authentication l t i a x=pathProgram l t i 0 x (List.ofFn a.path) := by
  simpa only [authentication,Nat.zero_add] using auth_program l t (htH l) i 0 x a.path

def leafBody (l : Fin 4) (t : Word) (i : Nat) (a : Opening l) (es : Fin (htL l)→Node129) : M (Option Node129) := do
  let tip ← V3.Spec.queryH (Frames.leafRequest l i t es)
  let root ← authentication l t i a (Frames.asWide (loNode tip))
  return some root

def rowBody (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (a : Opening l) :=
  chainProgram l t i d a >>= leafBody l t i a

theorem leafBody_trace (h : Hash) (l : Fin 4) (t : Word) (i : Nat) (a : Opening l) (es : Fin (htL l)→Node129) :
    queryTrace h (leafBody l t i a es)=Frames.leafRequest l i t es ::
      queryTrace h (pathProgram l t i 0 (Frames.asWide (loNode (h (Frames.leafRequest l i t es)))) (List.ofFn a.path)) := by
  simp only [leafBody,queryTrace_bind_final,trace_query,eval_queryH,List.singleton_append]
  change _ :: (_ ++ []) = _
  rw [List.append_nil,authentication_program]

theorem rowBody_trace (h : Hash) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) (a : Opening l) :
    queryTrace h (rowBody l t i d a)=bodyCalls h l t i d a := by
  rw [rowBody,queryTrace_bind_final,leafBody_trace]
  have re:=chains_eval h l t i d a
  change evalWithAnswerFn h (chainProgram l t i d a)=_ at re
  rw [re]
  rfl

theorem actual_calls (h : Hash) (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (cur : Node129)
    (d : Fin (htL l)→Nat) (ok : readDigits l (wordAnswer h p l ix cur)=some d) :
    let i:=ix%2^htH l
    let t:=BitVec.ofNat 64 (ix/2^htH l)
    queryTrace h (upper p l ix cur)=_root_.Sparse2928.wordQ l i (counter p l) t (flatten cur)::
      bodyCalls h l t i d (fromWire p l) := by
  let raw:=wordAnswer h p l ix cur
  let i:=ix%2^htH l
  let t:=BitVec.ofNat 64 (ix/2^htH l)
  let a:=fromWire p l
  let lo:=raw.extractLsb' 0 64
  let hi:=raw.extractLsb' 64 64
  change (if wotsAccept l lo hi then some (extractDigit l lo hi) else none)=some d at ok
  split at ok
  next valid =>
    cases Option.some.inj ok
    rw [upper,queryTrace_bind_final,trace_query,List.singleton_append,eval_queryH]
    apply congrArg (List.cons _)
    change queryTrace h (if !(wotsAccept l lo hi) then _ else _) = _
    simp only [valid,Bool.not_true,Bool.false_eq_true,if_false]
    exact rowBody_trace h l t i (extractDigit l lo hi) a
  next => contradiction

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.actual_calls
