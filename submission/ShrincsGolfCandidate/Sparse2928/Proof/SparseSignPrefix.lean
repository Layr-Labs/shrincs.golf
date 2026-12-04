import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestNarrow
import ShrincsGolfCandidate.Sparse2928.Proof.SparseForestReplay

namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

def offset : Nat → Nat | 0=>60 | 1=>90 | 2=>120 | 3=>152 | _=>180

theorem offsets (l : Fin 4) : offset l.val = htStart l ∧
    offset (l.val+1)=htStart l+htL l+htH l := by revert l;decide

def visited (n : Nat) (hn : n≤4) := (List.finRange n).map (fun j=> (⟨j.val,by omega⟩ : Fin 4))
theorem visited_succ (n : Nat) (hn : n+1≤4) : visited (n+1) hn = visited n (by omega) ++ [⟨n,by omega⟩] := by
  unfold visited;rw [List.finRange_succ_last];simp only [List.map_append,List.map_map,List.map_cons,List.map_nil];rfl
theorem visited_four : visited 4 (by decide)=List.finRange 4 := List.map_id _

def vstep (p : Wire.Decoded) (t : SampleTape.Fields) (a : Option Label) (l : Fin 4) : M (Option Label) :=
  match a with | none=>pure none | some x=> upper p l (t.1.val/2^(_root_.Sparse2928.layerShift l)) x

structure Prefix (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (n : Nat) (hn : n≤4) (a : Acc) : Prop where
  size : a.nodes.length=offset n
  narrow : ∀ j : Fin 180,j.val<a.nodes.length → Wire.lane j=none → Narrow (a.nodes.getD j.val zero)
  bounded : ∀ l : Fin 4,l.val<n → a.counters l<_root_.Sparse2928.trialCount (some l)
  replay : ∀ p : Wire.Decoded,(∀ j : Fin 180,j.val<a.nodes.length → p.nodes j=a.nodes.getD j.val zero) →
    (∀ l : Fin 4,l.val<n → counter p l=a.counters l) →
    run h ((visited n hn).foldlM (vstep p t) (some (run h (forest t p))))=some a.current
  publicRoot : n=4 → V3.Spec.packNode16 (node129To128 a.current) = run h (PublicKeygen.keygen sk)

theorem lane_forest (k : Fin 180) (hk : k.val<60) (empty : Wire.lane k=none) : 54≤k.val := by
  by_contra! a
  simp only [Wire.lane,dif_pos a] at empty
  contradiction

theorem lane_ht (l : Fin 4) (k : Fin 180) (lo : htStart l≤k.val) (empty : Wire.lane k=none) : htStart l+htL l≤k.val := by
  by_contra! lt
  have yes : ∀ (l : Fin 4) (k : Fin 180), htStart l≤k.val → k.val<htStart l+htL l → (Wire.lane k).isSome := by decide +kernel
  simpa [empty] using yes l k lo lt

theorem initial_prefix (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) :
    let y:=run h (forestSign sk t)
    Prefix h sk t 0 (by decide) ⟨y.1,y.2,fun _=>0⟩ := by
  let y:=run h (forestSign sk t)
  have forest:=forest_replays h sk t
  change y.2.length=60 ∧ _ at forest
  refine ⟨forest.1,?_,by omega,?_,by omega⟩
  · intro j small empty
    change j.val<y.2.length at small
    have cut:=lane_forest j (by omega) empty
    have eq:=forest_auth_narrow h sk t (j.val-54)
    simpa only [show 54+(j.val-54)=j.val by omega] using eq
  · intro p agrees _
    change some (run h (PublicVerify.forest t p))=some y.1
    apply congrArg some;apply forest.2
    intro k
    have g:=agrees ⟨k.val,by omega⟩ (by change k.val<y.2.length;omega)
    exact (show atSlot p k.val=_ from dif_pos (by omega)).trans g

theorem upper_step (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (l : Fin 4) (a b : Acc)
    (ok : Prefix h sk t l.val (by omega) a) (signed : run h (upperSign sk t.1 l a)=some b) :
    Prefix h sk t (l.val+1) (by omega) b := by
  let ix:=t.1.val/2^(_root_.Sparse2928.layerShift l)
  let i:=ix%2^htH l
  let addr:=BitVec.ofNat 64 (ix/2^htH l)
  let q:=fun c=>_root_.Sparse2928.wordQ l i c addr (flatten a.current)
  let trial:=run h (search q (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)
  have si : i<2^htH l := Nat.mod_lt _ (by positivity)
  simp only [run,upperSign,evalWithAnswerFn_bind,evalWithAnswerFn_pure] at signed
  cases he : trial with
  | none =>
    dsimp only [trial,run,q,addr,i,ix] at he
    rw [he] at signed;contradiction
  | some hit =>
    obtain ⟨c,ds⟩:=hit
    have token:=found h q (readDigits l) _ 0 c ds he
    have cb : c<_root_.Sparse2928.trialCount (some l) := by simpa using token.2.1
    let y:=run h (htTree sk l i addr ds)
    dsimp only [trial,run,q,addr,i,ix] at he
    rw [he] at signed
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at signed
    change some (Acc.mk y.1 (a.nodes++y.2) (Function.update a.counters l c))=some b at signed
    injection signed with eq;subst b
    have sizes:=offsets l
    have prefixSize : a.nodes.length=htStart l := ok.size.trans sizes.1
    have length : y.2.length=htL l+htH l := ht_proof_length h sk l addr i ds si
    refine ⟨by simp only [List.length_append,prefixSize,length];omega,?_,?_,?_,?_⟩
    · intro j small empty
      change Narrow ((a.nodes++y.2).getD j.val zero)
      by_cases old : j.val<a.nodes.length
      · rw [List.getD_append _ _ _ _ old];exact ok.narrow j old empty
      · have lo:=lane_ht l j (by omega) empty
        rw [List.getD_append_right _ _ _ _ (by omega),prefixSize]
        convert ht_auth_narrow h sk l addr i ds si (j.val-htStart l-htL l) using 3 <;> omega
    · intro k small
      change Function.update a.counters l c k<_
      by_cases ke:k=l
      · subst k;simpa using cb
      · rw [Function.update_of_ne ke];exact ok.bounded k (by have : k.val≠l.val:=fun e=>ke (Fin.ext e);omega)
    · intro p slots cs
      have oldSlots (j : Fin 180) (hj : j.val<a.nodes.length) : p.nodes j=a.nodes.getD j.val zero := by
        have e:=slots j (by change j.val<(a.nodes++y.2).length;rw [List.length_append];omega)
        exact e.trans (List.getD_append _ _ _ _ hj)
      have oldCtr (j : Fin 4) (hj:j.val<l.val) : counter p j=a.counters j := by
        have e:=cs j (by omega)
        exact e.trans (Function.update_of_ne (by intro eq;subst j;omega) _ _)
      have current:=ok.replay p oldSlots oldCtr
      rw [visited_succ,List.foldlM_append]
      simp only [run,evalWithAnswerFn_bind,List.foldlM_cons,List.foldlM_nil,evalWithAnswerFn_pure]
      change run h (vstep p t (run h ((visited l.val _).foldlM (vstep p t) (some (run h (forest t p))))) l)=some y.1
      rw [current]
      have cp : counter p l=c := (cs l (by omega)).trans (Function.update_self _ _ _)
      apply upper_replays h sk p l ix a.current ds
      · rw [cp];exact token.2.2
      · intro j
        have e:=slots ⟨htStart l+j.val,by have:=htEnd l;omega⟩
          (by change htStart l+j.val<(a.nodes++y.2).length;rw [List.length_append];omega)
        change _=(a.nodes++y.2).getD (htStart l+j.val) zero at e
        rwa [List.getD_append_right _ _ _ _ (by omega),prefixSize,Nat.add_sub_cancel_left] at e
    · intro last
      have layer : l=3 := Fin.ext (by change l.val=3;omega)
      subst l
      have bound : ix<256 := by
        change t.1.val/2^28<256;have:=t.1.isLt;change t.1.val<2^36 at this;omega
      have treezero : addr=0 := by
        change BitVec.ofNat 64 (ix/256)=0;rw [Nat.div_eq_of_lt bound];rfl
      change V3.Spec.packNode16 (node129To128 (run h (htTree sk 3 i addr ds)).1)=_
      rw [treezero]
      exact ht_final_pk h sk i si ds

end ShrincsGolfCandidate.Sparse2928.PublicSign
