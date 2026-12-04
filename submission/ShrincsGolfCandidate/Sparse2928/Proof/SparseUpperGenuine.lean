import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperCalls
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTopRoot

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
open V3.SecFinish (queryTrace)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 750000
set_option maxRecDepth 8000

def honestPath (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) :=
  run h (merkle 2 l.val t 0 (htH l) i (leafTable h sk l t))

def genuine (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat) : Opening l :=
  ⟨chainOpen h sk l t i d,fun j=>(honestPath h sk l t i).2.getD j.val zero⟩

theorem path_list {α : Type} {n : Nat} (xs : List α) (z : α) (length : xs.length=n) :
    List.ofFn (fun (j : Fin n)=>xs.getD j.val z)=xs := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length.symm
  · intro i _ hi
    simp only [List.getElem_ofFn,List.getD_eq_getElem _ _ hi]

theorem genuine_root (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat)
    (si : i<2^htH l) (dd : ∀ j,d j≤htW l-1) :
    rootValue h l t i d (genuine h sk l t i d)=(run h (htTree sk l i t d)).1 := by
  have e:=eval_merkle h 2 l t 0 (htH l) i (leafTable h sk l t) si
  change (honestPath h sk l t i).2.length=htH l ∧ _ at e
  have es : ends h l t i d (genuine h sk l t i d)=chainRoot h sk l t i := by
    funext j
    simpa only [run,eval_walk,ends,genuine] using replay_chain h sk l t i d j (dd j)
  have he : leafValue h l t i d (genuine h sk l t i d)=leafLabel h sk l t i := by
    unfold leafValue;rw [es];rfl
  have map : List.ofFn (genuine h sk l t i d).path=(honestPath h sk l t i).2 :=
    path_list _ _ e.1
  have leaf : leafTable h sk l t i=leafLabel h sk l t i := dif_pos si
  unfold rootValue
  rw [map,he,←leaf]
  exact e.2.trans (congrArg Prod.fst (eval_htTree h sk l t i d si)).symm

theorem genuine_narrow (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) (d : Fin (htL l)→Nat)
    (j : Fin (htH l)) : ((genuine h sk l t i d).path j).2.2=0 := by
  have ns (k : Nat) : Narrow (leafTable h sk l t k) := by unfold leafTable extend; split <;> rfl
  have m:=merkle_narrow h 2 l t 0 (htH l) i _ (Or.inl rfl) ns
  let xs:=(honestPath h sk l t i).2
  change Narrow (xs.getD j.val zero)
  by_cases v:j.val<xs.length
  · rw [List.getD_eq_getElem _ _ v];exact m.2 _ (List.getElem_mem v)
  · rw [List.getD_eq_default _ _ (by omega)];rfl

/-- Every collision alternative points to its proposed hash call on the physical
    decoding model's oracle trace. The right-hand input belongs to the actual
    deterministic secret-key opening of this same address and challenge. -/
theorem comparison_in_calls (h : Hash) (l : Fin 4) (t : Word) (i : Fin 4096) (d : Fin (htL l)→Nat)
    (a b : Opening l) (bad : BadComparison h l t i d a b) :
    ∃ p : Query×Query, p.1∈bodyCalls h l t i d a ∧
      (Collision loNode h p ∨ Collision loNode129 h p) := by
  rcases bad with ⟨p,mem,collision⟩|collision|⟨j,p,mem,collision⟩
  · refine ⟨p,List.mem_append_right _ (List.mem_cons_of_mem _ ?_),Or.inl collision⟩
    have mp : p.1∈_root_.List.map Prod.fst _ := List.mem_map.mpr ⟨p,mem,rfl⟩
    rw [path_calls] at mp
    simpa only [pairedPath,List.map_ofFn,Function.comp_def] using mp
  · exact ⟨_,List.mem_append_right _ (List.mem_cons_self ..),Or.inl collision⟩
  · refine ⟨p,List.mem_append_left _ ?_,Or.inr collision⟩
    have mp : p.1∈_root_.List.map Prod.fst _ := List.mem_map.mpr ⟨p,mem,rfl⟩
    rw [chain_calls] at mp
    exact gather_calls h (htL l) (fun j=>walk 0 l i j.val t (htW l-1-d j) (a.values j) (d j)) j p.1 mp

theorem genuine_extract (h : Hash) (sk : SecretKey) (p : Wire.Decoded) (l : Fin 4) (ix : Nat) (cur : Node129)
    (d : Fin (htL l)→Nat) (ok : readDigits l (wordAnswer h p l ix cur)=some d)
    (root : run h (upper p l ix cur) = some (run h (htTree sk l (ix%2^htH l) (BitVec.ofNat 64 (ix/2^htH l)) d)).1) :
    fromWire p l=genuine h sk l (BitVec.ofNat 64 (ix/2^htH l)) (ix%2^htH l) d ∨
      ∃ z : Query×Query, z.1∈queryTrace h (upper p l ix cur) ∧ (Collision loNode h z ∨ Collision loNode129 h z) := by
  let t:=BitVec.ofNat 64 (ix/2^htH l)
  have si:ix%2^htH l<2^htH l:=Nat.mod_lt _ (by positivity)
  let i : Fin 4096:=⟨ix%2^htH l,lt_of_lt_of_le si (stepBound l).2.2⟩
  let a:=fromWire p l
  let b:=genuine h sk l t i d
  have digits : ∀ j,d j≤htW l-1 := by
    dsimp only [readDigits] at ok
    split at ok
    · cases Option.some.inj ok;apply extractDigit_le_w_sub_one
    · contradiction
  have eq:=actual_upper h p l ix cur
  rw [ok,Option.map_some] at eq
  have output:=Option.some.inj (eq.symm.trans root)
  have good:rootValue h l t i d a=rootValue h l t i d b :=
    output.trans (genuine_root h sk l t i d si digits).symm
  rcases root_extract h l t i d a b digits (fun j=>⟨wire_narrow p l j,genuine_narrow h sk l t i d j⟩) good with same|bad
  · exact Or.inl same
  · obtain ⟨z,m,c⟩:=comparison_in_calls h l t i d a b bad
    refine Or.inr ⟨z,?_,c⟩
    rw [actual_calls h p l ix cur d ok];exact List.mem_cons_of_mem _ m

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.genuine_extract
