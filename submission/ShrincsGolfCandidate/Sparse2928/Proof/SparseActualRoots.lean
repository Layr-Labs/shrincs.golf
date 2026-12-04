import ShrincsGolfCandidate.Sparse2928.Proof.SparseStableForest
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCorrect
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWorkDirect
namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 600000
attribute [local irreducible] htTree forestSign PublicKeygen.keygen

noncomputable def blank (p : Position) : SampleTape.Fields :=
  ⟨p,⟨0,0⟩,(fun _=>0),0,(fun _=>RankedWords.middle 0),RankedWords.terminal 0⟩

noncomputable def roots (f : _root_.Sparse2928.GuidedHash) (sk : SecretKey) :
    (l : Fin 4) → Fin (_root_.Sparse2928.layerPositions l) → BitVec 129
  | ⟨0,_⟩,p => flatten (run (liftHash f) (forestSign sk (blank ⟨p.val,p.isLt⟩))).1
  | ⟨n+1,hn⟩,p => flatten (run (liftHash f)
      (htTree sk ⟨n,by omega⟩ 0 (BitVec.ofNat 64 p.val) (fun _=>0))).1

theorem position0 (p : Position) : (_root_.Sparse2928.layerIndex 0 p).val=p.val := Nat.div_one _
theorem forest_root (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) :
    flatten (run h (forestSign sk t)).1 = roots (_root_.Sparse2928.residual h) sk 0 (_root_.Sparse2928.layerIndex 0 t.1) := by
  apply congrArg flatten
  apply stable_forest h _ (same_residual h)
  exact Fin.ext (position0 t.1).symm

theorem next_index (l : Fin 4) (p : Position) (hn : l.val+1<4) :
    (p.val/2^(_root_.Sparse2928.layerShift l))/2^htH l =
    (_root_.Sparse2928.layerIndex ⟨l.val+1,hn⟩ p).val := by
  have s : _root_.Sparse2928.layerShift l+htH l=_root_.Sparse2928.layerShift ⟨l.val+1,hn⟩ := by
    revert l; decide
  unfold _root_.Sparse2928.layerIndex;rw [Nat.div_div_eq_div_mul,←pow_add,s]

theorem after_root (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (a b : Acc) (hn : l.val+1<4)
    (good : run h (upperSign sk p l a)=some b) :
    flatten b.current=roots (_root_.Sparse2928.residual h) sk ⟨l.val+1,hn⟩ (_root_.Sparse2928.layerIndex ⟨l.val+1,hn⟩ p) := by
  let ix:=p.val/2^(_root_.Sparse2928.layerShift l)
  let i:=ix%2^htH l
  let addr:=BitVec.ofNat 64 (ix/2^htH l)
  simp only [run,upperSign,evalWithAnswerFn_bind] at good
  split at good
  next c d _ =>
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Option.some.injEq] at good
    rw [←good]
    apply congrArg flatten
    change (run h (htTree sk l i addr d)).1 = (run (liftHash (_root_.Sparse2928.residual h))
      (htTree sk l 0 (BitVec.ofNat 64 (_root_.Sparse2928.layerIndex ⟨l.val+1,hn⟩ p).val) (fun _=>0))).1
    rw [←next_index l p hn]
    apply stable_ht h _ (same_residual h) sk l addr _ _ _ _ (Nat.mod_lt _ (by positivity)) (by positivity)
  next => contradiction

theorem before_root (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (l : Fin 4) (a : Acc)
    (reached : run h ((visited l.val (by omega)).foldlM (step sk t.1) (some
      ⟨(run h (forestSign sk t)).1,(run h (forestSign sk t)).2,fun _=>0⟩))=some a) :
    flatten a.current=roots (_root_.Sparse2928.residual h) sk l (_root_.Sparse2928.layerIndex l t.1) := by
  obtain ⟨n,lim⟩:=l
  cases n with
  | zero =>
    change some _=some a at reached
    injection reached with e;subst a
    exact forest_root h sk t
  | succ n =>
    change run h ((visited (n+1) _).foldlM _ _)=_ at reached
    rw [visited_succ,List.foldlM_append] at reached
    simp only [run,evalWithAnswerFn_bind,List.foldlM_cons,List.foldlM_nil,evalWithAnswerFn_pure,step] at reached
    split at reached
    next => contradiction
    next prev _ => exact after_root h sk t.1 ⟨n,by omega⟩ prev a lim reached

theorem search_ctr {α : Type} (h : Hash) (q : Nat→Query) (read : BitVec 256→Option α)
    (fuel start : Nat) :
    (run h (search q read fuel start)).map Prod.fst =
      V3.Spec.findCtrAux (fun i=>(read (h (q i))).isSome) fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [run,search,evalWithAnswerFn_bind,eval_queryH,V3.Spec.findCtrAux]
    by_cases e:read (h (q start))=none
    · simp only [e,Option.isSome_none,Bool.false_eq_true,if_false];exact ih _
    · obtain ⟨x,eq⟩:=Option.ne_none_iff_exists'.mp e
      simp only [eq,Option.isSome_some,if_true,evalWithAnswerFn_pure,Option.map_some]

theorem ft_counter (h : Hash) (sk : SecretKey) (m : Message) :
    let f:=_root_.Sparse2928.ftsFor h sk m
    (run h (search f.query SampleTape.decode (_root_.Sparse2928.trialCount none) 0)).map Prod.fst=f.ctr h := by
  dsimp only;rw [search_ctr];simp only [SignCost.message_gate];rfl

theorem position_read {raw : BitVec 256} {t : SampleTape.Fields} (ok : SampleTape.decode raw=some t) :
    t.1=_root_.Sparse2928.treePosition raw := by
  unfold SampleTape.decode at ok
  obtain ⟨v,found,eq⟩:=Option.map_eq_some_iff.mp ok
  subst t
  exact Fin.ext (DigestGate.position_field found)

theorem ft_position (h : Hash) (sk : SecretKey) (m : Message) (c : Nat) (t : SampleTape.Fields)
    (ok : run h (search (_root_.Sparse2928.ftsFor h sk m).query SampleTape.decode (_root_.Sparse2928.trialCount none) 0)=some (c,t)) :
    t.1=_root_.Sparse2928.ftsTree (_root_.Sparse2928.ftsFor h sk m) h := by
  let f:=_root_.Sparse2928.ftsFor h sk m
  have ct:=ft_counter h sk m
  change (run h (search f.query SampleTape.decode _ 0)).map Prod.fst=f.ctr h at ct
  change run h (search f.query SampleTape.decode _ 0)=some (c,t) at ok
  rw [ok] at ct
  change some c=f.ctr h at ct
  change t.1=_root_.Sparse2928.ftsTree f h
  rw [_root_.Sparse2928.ftsTree,←ct]
  exact position_read (found h f.query SampleTape.decode _ 0 c t ok).2.2

end ShrincsGolfCandidate.Sparse2928.PublicSign
