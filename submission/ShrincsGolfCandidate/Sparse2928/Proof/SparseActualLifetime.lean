import ShrincsGolfCandidate.Sparse2928.Proof.SparseActualRoots
namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests PublicVerify
open _root_.Sparse2928.Digits
open scoped ENNReal
set_option maxHeartbeats 600000
attribute [local irreducible] htTree forestSign PublicKeygen.keygen

theorem word_counter (h : Hash) (l : Fin 4) (leaf : Nat) (addr : Word) (x : BitVec 129) :
    let s:=_root_.Sparse2928.wordSearch l leaf addr x
    (run h (search s.query (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)).map Prod.fst=s.ctr h := by
  dsimp only;rw [search_ctr];simp only [SignCost.read_isSome];rfl

theorem upper_succeeds (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (l : Fin 4) (a : Acc)
    (root : flatten a.current = roots (_root_.Sparse2928.residual h) sk l (_root_.Sparse2928.layerIndex l t.1))
    (ok : ¬_root_.Sparse2928.signingFailure roots h sk) : (run h (upperSign sk t.1 l a)).isSome := by
  let ix:=t.1.val/2^(_root_.Sparse2928.layerShift l)
  let i:=ix%2^htH l
  let addr:=BitVec.ofNat 64 (ix/2^htH l)
  let q:=fun c=>_root_.Sparse2928.wordQ l i c addr (flatten a.current)
  let s:=_root_.Sparse2928.wotsFor roots h sk l (_root_.Sparse2928.layerIndex l t.1)
  have ct : (run h (search q (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)).map Prod.fst=s.ctr h := by
    unfold q;rw [root];apply word_counter
  have hit : (run h (search q (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0))≠none := by
    intro miss;rw [miss] at ct;exact ok (Or.inr ⟨l,_,ct.symm⟩)
  obtain ⟨⟨c,ds⟩,got⟩:=Option.ne_none_iff_exists'.mp hit
  dsimp only [q,i,addr,ix,run] at got
  simp only [run,upperSign,evalWithAnswerFn_bind,got,evalWithAnswerFn_pure,Option.isSome_some]

theorem all_layers (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (n : Nat) (hn : n≤4)
    (ok : ¬_root_.Sparse2928.signingFailure roots h sk) :
    (run h ((visited n hn).foldlM (step sk t.1) (some
      ⟨(run h (forestSign sk t)).1,(run h (forestSign sk t)).2,fun _=>0⟩))).isSome := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let l : Fin 4:=⟨n,by omega⟩
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp (ih (by omega))
    have root:=before_root h sk t l a ha
    have good:=upper_succeeds h sk t l a root ok
    rw [visited_succ,List.foldlM_append]
    dsimp only [run] at ha
    simp only [run,evalWithAnswerFn_bind,List.foldlM_cons,List.foldlM_nil,evalWithAnswerFn_pure,ha,step]
    exact good

theorem guaranteed (h : Hash) (sk : SecretKey) (m : Message) (ok : ¬_root_.Sparse2928.signingFailure roots h sk) :
    (run h (sign sk m)).isSome := by
  let f:=_root_.Sparse2928.ftsFor h sk m
  let searchResult:=run h (search f.query SampleTape.decode (_root_.Sparse2928.trialCount none) 0)
  have hit : searchResult≠none := by
    intro miss
    have c:=ft_counter h sk m
    change searchResult.map Prod.fst=f.ctr h at c
    rw [miss] at c
    exact ok (Or.inl ⟨m,c.symm⟩)
  obtain ⟨⟨c,t⟩,ft⟩:=Option.ne_none_iff_exists'.mp hit
  have all:=all_layers h sk t 4 (by decide) ok
  rw [visited_four] at all
  simp only [run,sign,evalWithAnswerFn_map,signDecoded,evalWithAnswerFn_bind,eval_queryH]
  dsimp only [searchResult,f,run,_root_.Sparse2928.ftsFor] at ft
  rw [ft]
  simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Option.isSome_map]
  exact all

theorem all_messages (sk : SecretKey) :
    Pr[fun F => ∃ m,run (_root_.Sparse2928.extend ∅ F) (sign sk m)=none | _root_.Sparse2928.drawTable] ≤ FAILURE := by
  refine (probEvent_mono (q:=fun F=>_root_.Sparse2928.signingFailure roots (_root_.Sparse2928.extend ∅ F) sk) ?_).trans
    (_root_.Sparse2928.any_signing_failure roots sk)
  intro f _
  rintro ⟨m,miss⟩
  by_contra good
  have ok:=guaranteed _ sk m good
  rw [miss] at ok
  exact Bool.noConfusion ok

end ShrincsGolfCandidate.Sparse2928.PublicSign
#print axioms ShrincsGolfCandidate.Sparse2928.PublicSign.all_messages
