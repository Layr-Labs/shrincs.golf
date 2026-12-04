import ShrincsGolfCandidate.V3.SecShort
import ShrincsGolfCandidate.V3.Compact2941.ShortEvidence
import ShrincsGolfCandidate.V3.Compact2941.SecurityTable

namespace ShrincsGolfCandidate.V3.Compact2941.Recovery
open ShrincsGolf OracleComp OracleSpec Spec Requests Digits BgsCode Extraction SecCodec SecFinalTransfer Wire
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

def choose {β : Type} (ask : Nat → OracleComp HashSpec β) (accept : β → Bool) (k b : Nat) :
    OracleComp HashSpec Nat :=
  (fun r : Option (Nat × β) => (r.map Prod.fst).getD b) <$> candOracle ask accept k b

theorem eval_choose {β : Type} (h : Hash) (ask : Nat → OracleComp HashSpec β)
    (accept : β → Bool) (k b : Nat) :
    evalWithAnswerFn h (choose ask accept k b) =
      (findCtrAux (fun i => accept (evalWithAnswerFn h (ask i))) k b).getD b := by
  rw [choose,evalWithAnswerFn_map,eval_candOracle]
  cases findCtrAux (fun i => accept (evalWithAnswerFn h (ask i))) k b <;> rfl

theorem candCap {β : Type} (h : Hash) (ask : Nat → OracleComp HashSpec β)
    (accept : β → Bool) (one : ∀ i, Spec.hashCalls h (ask i)=1) (k b : Nat) :
    Spec.hashCalls h (candOracle ask accept k b) ≤ k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [candOracle,hashCalls_bind,one]
    split
    · simp [hashCalls_pure]
    · have h' := ih (b+1);omega

private theorem mapCalls {α β} (h : Hash) (p : OracleComp HashSpec α) (f : α → β) :
    Spec.hashCalls h (f <$> p)=Spec.hashCalls h p := by
  rw [map_eq_pure_bind,hashCalls_bind,hashCalls_pure,Nat.add_zero]

theorem chooseCap {β : Type} (h : Hash) (ask : Nat → OracleComp HashSpec β)
    (accept : β → Bool) (one : ∀ i, Spec.hashCalls h (ask i)=1) (k b : Nat) :
    Spec.hashCalls h (choose ask accept k b) ≤ k := by
  rw [choose,mapCalls];exact candCap h ask accept one k b

def fts (m : Message) (s : Sig) :=
  choose (fun i => queryH (reqHMsg i s.rand m)) hmsgAccept kFts s.ctrFts.toNat

def layer (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :=
  (withCtr s) <$> choose (fun i => queryNodeHash (reqWotsDigest l.val (htLeafIdx t l) i (htTreeAddr t l) cur))
    (fun p => wotsAccept l p.1 p.2) (kHt l) s.ctr.toNat

theorem eval_fts (h : Hash) (m : Message) (s : Sig) :
    evalWithAnswerFn h (fts m s) = (ftsRecCtr h m s).getD s.ctrFts.toNat :=
  eval_choose .. 

theorem eval_layer (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :
    evalWithAnswerFn h (layer t l s cur)=recLayer h t l s cur := by
  rw [layer,evalWithAnswerFn_map,eval_choose]
  rfl

def recover (m : Message) (s : Sig) : OracleComp HashSpec Sig := do
  let c ← fts m s
  let ans ← queryH (reqHMsg c s.rand m)
  let d := decodeHMsg ans
  let t := d.treeIdx.val
  let b ← bgsOracle d s.uPath s.bgs6 s.bgs7
  let l0 ← layer t 0 (s.ht 0) b
  let r0 ← htLayerOracle t 0 l0 b
  let l1 ← layer t 1 (s.ht 1) (r0.getD b)
  let r1 ← htLayerOracle t 1 l1 (r0.getD b)
  let l2 ← layer t 2 (s.ht 2) (r1.getD b)
  let r2 ← htLayerOracle t 2 l2 (r1.getD b)
  let l3 ← layer t 3 (s.ht 3) (r2.getD b)
  return {s with ctrFts:=BitVec.ofNat 25 c,ht:=htOf l0 l1 l2 l3}

theorem eval_recover (h : Hash) (m : Message) (s : Sig) :
    evalWithAnswerFn h (recover m s)=recoveredSig h m s := by
  simp only [recover,evalWithAnswerFn_bind,eval_fts,eval_bgsOracle,eval_layer,eval_htLayerOracle,evalWithAnswerFn_pure]
  rfl

theorem xmssCap (h : Hash) (l : Fin 4) (tree : BitVec 64) (lf : Nat)
    (leaf : Node) (auth : Fin (htH l) → Node) (k : Nat) :
    Spec.hashCalls h (xmssOracle l tree lf leaf auth k) ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [xmssOracle,hashCalls_bind]
    split
    · split
      · dsimp only
        split
        · rw [mapCalls,hashCalls_node];omega
        · rw [hashCalls_pure];omega
      · rw [hashCalls_pure];omega
    · rw [hashCalls_pure];omega

theorem layerCap (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :
    Spec.hashCalls h (htLayerOracle t l s cur) ≤ 1600 := by
  rw [htLayerOracle,hashCalls_bind,hashCalls_node]
  split
  · rw [hashCalls_pure];decide
  · rw [hashCalls_bind,hashCalls_gather,hashCalls_bind,hashCalls_node]
    simp only [hashCalls_chain]
    have w : htW l ≤ 68 := by fin_cases l <;> decide
    have d : htH l ≤ 10 := by fin_cases l <;> decide
    have n := htL_le_22 l
    have su (f : Fin (htL l) → Nat) (b : ∀ j,f j≤68) : (∑ j, f j) ≤ 22*68 := by
      calc
        (∑ j, f j) ≤ ∑ _ : Fin (htL l), (68 : Nat) := Finset.sum_le_sum (fun j _ => b j)
        _ = htL l*68 := by simp
        _ ≤ 22*68 := by omega
    have xm := xmssCap h l (htTreeAddr t l) (htLeafIdx t l)
    apply Nat.le_trans (Nat.add_le_add (Nat.le_refl 1) (Nat.add_le_add (su _ (fun j => by omega))
      (Nat.add_le_add (Nat.le_refl 1) (xm _ _ _)))) (by omega)

theorem bindCap {α β} (h : Hash) (p : OracleComp HashSpec α) (f : α → OracleComp HashSpec β)
    (u v : Nat) (hp : Spec.hashCalls h p ≤ u) (hf : ∀ x, Spec.hashCalls h (f x)≤v) :
    Spec.hashCalls h (p >>= f) ≤ u+v := by
  rw [hashCalls_bind]
  exact Nat.add_le_add hp (hf _)

theorem layerSearchCap (h : Hash) (t : Nat) (l : Fin 4) (s : HtLayerSig l) (cur : Node) :
    Spec.hashCalls h (layer t l s cur)≤16 := by
  rw [layer,mapCalls];exact (chooseCap h _ _ (fun i => hashCalls_node h _) _ _).trans (by fin_cases l <;> decide)

theorem recoverCap (h : Hash) (m : Message) (s : Sig) : Spec.hashCalls h (recover m s) ≤ 7000 := by
  unfold recover
  apply le_trans ?_ (show 16+(1+(473+(16+(1600+(16+(1600+(16+(1600+(16+0)))))))))≤7000 by decide)
  apply bindCap;exact chooseCap h _ _ (fun i => rfl) _ _
  intro c
  apply bindCap;exact Nat.le_refl 1
  intro ans
  apply bindCap;exact (hashCalls_bgsOracle h _ _ _ _).le
  intro b
  apply bindCap;exact layerSearchCap h _ _ _ _
  intro l0
  apply bindCap;exact layerCap h _ _ _ _
  intro r0
  apply bindCap;exact layerSearchCap h _ _ _ _
  intro l1
  apply bindCap;exact layerCap h _ _ _ _
  intro r1
  apply bindCap;exact layerSearchCap h _ _ _ _
  intro l2
  apply bindCap;exact layerCap h _ _ _ _
  intro r2
  apply bindCap;exact layerSearchCap h _ _ _ _
  intro l3;exact Nat.le_refl 0

def expand (m : Message) (w : Short) : OracleComp HashSpec (Option Long) :=
  if usable (compactView w) then
    (fun s => let v:=encodeSig s; if pack v=some w then some v else none) <$> recover m (ShortModel.signature w)
  else pure none

theorem expand_eq (h : Hash) (m : Message) (w : Short) :
    evalWithAnswerFn h (expand m w) = if usable (compactView w) then
      some (encodeSig (recoveredSig h m (ShortModel.signature w))) else none := by
  by_cases ok : usable (compactView w)
  · simp only [expand,if_pos ok,evalWithAnswerFn_map,eval_recover,ShortModel.recoveredPack h m w ok,if_true]
  · simp only [expand,if_neg ok,evalWithAnswerFn_pure]

theorem expand_right (h : Hash) (m : Message) (w : Short) (v : Long)
    (found : evalWithAnswerFn h (expand m w)=some v) : pack v=some w := by
  rw [expand_eq] at found
  by_cases ok : usable (compactView w)
  · rw [if_pos ok,Option.some.injEq] at found
    rw [← found]
    exact ShortModel.recoveredPack h m w ok
  · simp only [if_neg ok] at found
    cases found

theorem expandCap (h : Hash) (m : Message) (w : Short) : Spec.hashCalls h (expand m w) ≤ 7000 := by
  unfold expand;split
  · rw [mapCalls];exact recoverCap h m _
  · rw [hashCalls_pure];decide

end ShrincsGolfCandidate.V3.Compact2941.Recovery
