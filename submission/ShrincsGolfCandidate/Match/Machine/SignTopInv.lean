import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.S2795.RedCircuitFts
set_option Elab.async false

/-! # Ranges and lengths of the selected openings under arbitrary hash answers -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf OracleComp OracleSpec RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Corr ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (seqM searchSkipM)

open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img

set_option maxRecDepth 8000

/-! ### Results of a computation under all answers. `Leaves` is `Base.PathInv` -/

/-- Every result of `oa`, under all answers, satisfies `Q`. -/
def Leaves {α : Type} (Q : α → Prop) (oa : OracleComp HashSpec α) : Prop := OracleComp.construct Q (fun _ _ next => ∀ v, next v) oa

theorem lv_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Leaves Q (pure a : OracleComp HashSpec α) := h
theorem lv_query {Q : BitVec 256 → Prop} (q : Query) (h : ∀ v, Q v) : Leaves Q (hQuery q) := h
theorem lv_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (h : Leaves P oa) (hf : ∀ a, P a → Leaves Q (f a)) : Leaves Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [pure_bind]; exact hf a h
  | query_bind q k ih => rw [bind_assoc]; exact fun v => ih v (h v)
theorem lv_true {α : Type} (oa : OracleComp HashSpec α) : Leaves (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih => exact fun v => ih v
theorem lv_mono {α : Type} {P Q : α → Prop} {oa : OracleComp HashSpec α} (h : Leaves P oa) (hPQ : ∀ a, P a → Q a) : Leaves Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hPQ a h
  | query_bind q k ih => exact fun v => ih v (h v)

theorem lv_seq {α : Type} {f : Nat → OracleComp HashSpec α} {P : Nat → α → Prop} (d : α) : ∀ n i, (∀ j, i ≤ j → j < i + n → Leaves (P j) (f j)) →
    Leaves (fun r => r.length = n ∧ ∀ j < n, P (i + j) (r.getD j d)) (seqM f n i)
  | 0, _, _ => lv_pure ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, i, h => by
    refine lv_bind (h i le_rfl (by omega)) fun a ha => lv_bind (lv_seq d n (i + 1) fun j h1 h2 => h j (by omega) (by omega)) fun as has => lv_pure ⟨by simp [has.1], ?_⟩
    intro j hj
    cases j with
    | zero => simpa using ha
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using has.2 j (by omega)

theorem mem_getD {α : Type} {l : List α} {x d : α} (h : x ∈ l) : ∃ i < l.length, l.getD i d = x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
  exact ⟨i, hi, (List.getElem_eq_getD d).symm⟩

/-- All results of one kind. -/
theorem lv_seq' {α : Type} {f : Nat → OracleComp HashSpec α} {P : α → Prop} (d : α) (n i : Nat) (h : ∀ j, Leaves P (f j)) :
    Leaves (fun r => r.length = n ∧ ∀ x ∈ r, P x) (seqM f n i) :=
  lv_mono (lv_seq (P := fun _ => P) d n i fun j _ _ => h j) fun r hr => ⟨hr.1, fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_getD (d := d) hx; exact hr.2 j (hr.1 ▸ hj)⟩

def wayR : Tr → List Bool → Option Nat
  | .tip r, [] => some r
  | .join _ _ a b, x :: xs => wayR (if x then b else a) xs
  | _, _ => none

theorem path_fit : ∀ (bs : List Bool) (t : Tr) (x : VT) (R : Nat), Fit t x → wayR t bs = some R → (x.path bs).1.length = bs.length ∧ (∀ y ∈ (x.path bs).1, InMerkle y) ∧ (x.path bs).2 < R
  | [], .tip r, .low v n _, R, h, hw => by cases hw; exact ⟨rfl, fun _ h => (by cases h), h.2⟩
  | [], .join _ _ _ _, _, _, _, hw => by cases hw
  | _ :: _, .tip _, _, _, _, hw => by cases hw
  | _, .tip _, .up _ _ _ _, _, h, _ => h.elim
  | _, .join _ _ _ _, .low _ _ _, _, h, _ => h.elim
  | b :: bs, .join _ _ t1 t2, .up v x y _, R, h, hw => by
    have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by
      cases t <;> cases x <;> first | exact h.1 | exact h.elim
    cases b
    · have ih := path_fit bs t1 x R h.2.1 hw
      refine ⟨by simp [VT.path, ih.1], fun z hz => ?_, ih.2.2⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact ih.2.1 z hz
      · rw [List.mem_singleton.1 hz]; exact vl _ _ h.2.2
    · have ih := path_fit bs t2 y R h.2.2 hw
      refine ⟨by simp [VT.path, ih.1], fun z hz => ?_, ih.2.2⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact ih.2.1 z hz
      · rw [List.mem_singleton.1 hz]; exact vl _ _ h.2.1

theorem open_fit {t : Tr} {p : VT × VT} {bs : List Bool} {R : Nat} (h : FitPair t p) (hw : wayR t bs = some R) :
    (openPair p bs).1.length = bs.length ∧ (∀ y ∈ (openPair p bs).1, InMerkle y) ∧ (openPair p bs).2 < R := by
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 =>
    cases bs with
    | nil => cases hw
    | cons x xs => exact path_fit (x :: xs) (.join b n t1 t2) (.up 0 p.1 p.2 0) R ⟨by decide, h.1, h.2⟩ hw

theorem way_ht : ∀ l < 4, ∀ lf < htN l, wayR (htShape l) (leafRoute l lf) = some (mNonce l) := by decide +kernel
theorem route_len (n i : Nat) : (route n i).length = n := by simp [route]

/-- What a successful few-time layer returns. -/
structure FtsFine (u : Nat) (f : FtsOut) : Prop where
  g : InStep1 f.guard
  el : f.edges.length = 46
  e : ∀ x ∈ f.edges, InChain x
  pl : f.path.length = u
  p : ∀ x ∈ f.path, InMerkle x
  n : f.nonce < mNonce 4

theorem uLog_le (p : HTPos) : 4 ≤ p.uLog ∧ p.uLog ≤ 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> omega

theorem htChain_in (l tree lf ch : Nat) : ∀ n st nd, InChain nd → Leaves InChain (htChainM l tree lf ch st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => htChain_in l tree lf ch n (st + 1) _ (Corr.inChain_chainNodeOf a)

/-- Opened chain values of one leaf. -/
def ChOk (l : Nat) (cs : List Node) : Prop := cs.length = htL l ∧ ∀ x ∈ cs, InChain x

theorem foldChain_in (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, InChain nd → Leaves InChain (Scheme.Fold.foldChainM l tree lf ch es st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => foldChain_in l tree lf ch es n (st + 1) _ (Corr.inChain_chainNodeOf a)
theorem foldA_add (l : Nat) : Fold.foldA l + 3 = htL l := by
  unfold Fold.foldA; unfold htL; split <;> rfl

/-! ### Layers -/

/-- What a successful layer returns. -/
structure Fine (t3 : Scheme.Top) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : o.ctr < htMaxCtr l
  nonce : o.nonce < mNonce l
  ch : ChOk l o.chains
  pl : o.path.length = pathLen l (p.leafAt l)
  path : ∀ x ∈ o.path, InMerkle x
  top : l = 3 → o.path = (authPath 3 (p.leafAt 3) t3.pair).1
  a0 : InLeaf l (o.path.getD 0 0)
theorem leaf_lt (p : HTPos) : ∀ l < 4, p.leafAt l < htN l := Bind.leafAt_lt p
def CacheRange (t3 : Scheme.Top) := ∀ lf < htN 3, ∀ c < htL 3, ∀ k < 7,
  InChain (Sparse.read (t3.cache.getD lf []) c k)

theorem sparseOpen_in (t3 : Scheme.Top) (cache : CacheRange t3) (lf : Nat) (hl : lf < htN 3) (ds : List Nat) :
    Leaves (ChOk 3) (Sparse.openM lf (t3.cache.getD lf []) ds) := by
  unfold Sparse.openM
  refine lv_mono (lv_seq (P := fun _ => InChain) 0 _ _ ?_) ?_
  · intro j _ hj
    rw [Nat.zero_add] at hj
    have h := cache lf hl j hj ((htW 3 - 1 - ds.getD j 0) / 8) (by change (43 - 1 - _)/8 < 7; omega)
    simp only [Sparse.resumeM]
    split
    · exact htChain_in _ _ _ _ _ _ _ h
    · exact foldChain_in _ _ _ _ _ _ _ _ h
  · intro xs hx
    refine ⟨hx.1,fun x he => ?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_getD (d := 0) he
    exact hx.2 i (by rw [← hx.1]; exact hi)


theorem auth_fit {l : Nat} (p : HTPos) (hl : l < 4) {q : VT × VT} (hq : FitPair (htShape l) q) :
    (authPath l (p.leafAt l) q).1.length = pathLen l (p.leafAt l) ∧
    (∀ x ∈ (authPath l (p.leafAt l) q).1, InMerkle x) ∧
    (authPath l (p.leafAt l) q).2 < mNonce l ∧
    InLeaf l ((authPath l (p.leafAt l) q).1.getD 0 0) := by
  have h := open_fit hq (way_ht l hl _ (leaf_lt p l hl))
  exact ⟨h.1.trans (route_len _ _),h.2.1,h.2.2,inLeaf_of_single rfl (getD_in (by decide) h.2.1 _)⟩

theorem topFineU (seed : BitVec 128) (t3 : Scheme.Top) (p : HTPos) (ds : List Nat)
    (fit : FitPair (htShape 3) t3.pair) (cache : CacheRange t3) :
    PathInv (Fine t3 p 3) (signTopM seed t3 p ds) := by
  obtain ⟨a,b,c,d⟩ := auth_fit p (by decide) fit
  exact lv_bind (sparseOpen_in t3 cache _ (leaf_lt p 3 (by decide)) ds) fun cs hcs =>
    lv_pure ⟨Nat.one_pos,c,hcs,a,b,fun _ => rfl,d⟩

def ActiveIn (xs : Active) := ∀ ys ∈ xs, ∀ x ∈ ys, InChain x

theorem trace_in {run : Nat → Nat → Node → OracleComp HashSpec Node}
    (h : ∀ st x, InChain x → Leaves InChain (run st 1 x)) (save : Bool) :
    ∀ n st x, InChain x → Leaves (fun z => ∀ y ∈ z.2, InChain y) (traceM run save n st x)
  | 0,_,_,hx => lv_pure (by cases save <;> simp [hx])
  | n+1,st,x,hx => by
    refine lv_bind (h st x hx) fun y hy => lv_bind (trace_in h save n _ _ hy) fun z hz => ?_
    exact lv_pure (by cases save <;> simp [hx]; exact hz)

theorem active_in (l tree lf : Nat) (co : List Nat) (save : Bool) :
    Leaves (fun r => ActiveIn r.2) (htLeafM l tree lf co save) := by
  refine lv_bind (lv_seq' (P := fun x => ∀ y ∈ x.2, InChain y) (0,[]) _ _ fun c =>
    trace_in (fun st x h => htChain_in _ _ _ _ _ _ _ h) save _ _ _ (start_in _ _ _)) fun cs hcs => ?_
  refine lv_bind (lv_seq' (P := fun x => ∀ y ∈ x.2, InChain y) (0,[]) _ _ fun c =>
    trace_in (fun st x h => foldChain_in _ _ _ _ _ _ _ _ h) save _ _ _ (start_in _ _ _)) fun ts hts => ?_
  refine lv_pure fun ys hy => ?_
  dsimp only at hy
  split at hy
  · obtain ⟨y,h,rfl⟩ := List.mem_map.1 hy
    exact (List.mem_append.1 h).elim (hcs.2 y) (hts.2 y)
  · cases hy

theorem all_active (seed : BitVec 128) (l tree lf : Nat) :
    Leaves (fun r => ActiveIn r.2) (htLeavesM seed l tree (some lf)) := by
  refine lv_bind (lv_seq' (P := fun g => ∀ x ∈ g, ActiveIn x.2) [] _ _ fun _ =>
    lv_bind (lv_true _) fun _ _ => lv_mono (lv_seq' (P := fun x => ActiveIn x.2) ([],[]) _ _
      fun _ => active_in _ _ _ _ _) fun _ h => h.2) fun gs hs => lv_pure fun ys hy => ?_
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.1 hy
  obtain ⟨g,hg,hx⟩ := List.mem_flatten.1 hx
  exact hs.2 _ hg x hx _ h

theorem open_fine {t3 : Scheme.Top} {p : HTPos} {l : Nat} (hl : l < 3)
    {w : Selected} {xs : Active} (h : ActiveIn xs) (fit : FitPair (htShape l) w.pair) (ds : List Nat) :
    Fine t3 p l (openLayer p l w xs ds) := by
  obtain ⟨a,b,c,d⟩ := auth_fit p (by omega) fit
  refine ⟨Nat.one_pos,c,⟨by simp [openLayer],?_⟩,a,b,?_,d⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hx
    apply getD_in zero_chain
    by_cases h' : i < xs.length
    · rw [← List.getElem_eq_getD (h:=h')]; exact h _ (List.getElem_mem h')
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; simp
  · intro h; omega

theorem layerFineU (t3 : Scheme.Top) (seed : BitVec 128) (p : HTPos) (l : Nat)
    (up : Node) (c : PrefixCache) (hl : l < 3) :
    PathInv (fun r => ∀ w xs c', r = some (w,xs,c') → FitPair (htShape l) w.pair →
      ∀ ds, Fine t3 p l (openLayer p l w xs ds))
      (signTreeS (againU fullUP) seed p l up c) := by
  unfold signTreeS
  dsimp only
  split
  · refine lv_bind (lv_true _) fun co _ => lv_bind (active_in _ _ _ co _) fun x h =>
      lv_pure fun w xs c' e fit => ?_
    cases e
    exact open_fine hl h fit
  · refine lv_bind (P := fun r => ActiveIn r.active) ?_ fun x h => ?_
    · exact lv_bind (all_active _ _ _ _) fun _ h => lv_bind (lv_true _) fun _ _ => lv_pure h
    split
    · exact lv_pure (by simp)
    · refine lv_pure fun w xs c' e fit => ?_
      cases e
      exact open_fine hl h fit
theorem ftsRed_step1 (r d st : Nat) (a : BitVec 256) : InStep1 (ftsRed r d st a) := by
  unfold ftsRed; split
  · exact Corr.inStep1_step1NodeOf a
  · exact chain_step1 (Corr.inChain_chainNodeOf a)

theorem ftsChain_step1 (pos r ow d idx : Nat) : ∀ n st nd, InStep1 nd → Leaves InStep1 (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h => lv_pure h
  | n + 1, st, _, _ => lv_bind (lv_query _ fun _ => trivial) fun a _ => ftsChain_step1 pos r ow d idx n (st + 1) _ (ftsRed_step1 r d st a)

theorem ftsChain_in (pos r ow d idx : Nat) : ∀ n st nd, (n = 0 → InChain nd) → (r = 14 ∧ d = 2 → 2 ≤ st + n) → Leaves InChain (ftsChainM pos r ow d idx st n nd)
  | 0, _, _, h, _ => lv_pure (h rfl)
  | n + 1, st, _, _, h2 => lv_bind (lv_query _ fun _ => trivial) fun a _ =>
      ftsChain_in pos r ow d idx n (st + 1) _ (fun hn => by
        unfold ftsRed; rw [if_neg fun h => by have := h2 ⟨h.1, h.2.1⟩; omega]; exact Corr.inChain_chainNodeOf a) fun h => by have := h2 h; omega

/-- A level without the guard. -/
theorem ftsSave_in (pos r ow d idx e : Nat) (nd : Node) (h : InChain nd) (hd : ¬(r = 14 ∧ d = 2)) :
    Leaves (fun x => InChain x.1 ∧ InChain x.2) (ftsChainSaveM pos r ow d idx e nd) :=
  lv_bind (ftsChain_in _ _ _ _ _ _ _ _ (fun _ => h) fun h' => absurd h' hd) fun _ hm =>
    lv_bind (ftsChain_in _ _ _ _ _ _ _ _ (fun _ => hm) fun h' => absurd h' hd) fun _ hf => lv_pure ⟨hf, hm⟩

theorem ftsGuard_in (pos ow idx e : Nat) (nd : Node) (h : InStep1 nd) : Leaves (fun x => InChain x.1 ∧ InStep1 x.2) (ftsChainSaveM pos 14 ow 2 idx e nd) := by
  have hc : cap 14 2 = 19 := rfl
  unfold ftsChainSaveM
  rw [hc]
  by_cases he : e = 0
  · subst he
    exact lv_bind (ftsChain_in _ _ _ _ _ _ _ _ (fun h => absurd h (by decide)) fun _ => by decide) fun _ hm => lv_bind (lv_pure hm) fun _ hf => lv_pure ⟨hf, chain_step1 hm⟩
  · exact lv_bind (ftsChain_step1 _ _ _ _ _ _ _ _ h) fun _ hm =>
      lv_bind (ftsChain_in _ _ _ _ _ _ _ _ (fun h => absurd h he) fun _ => by omega) fun _ hf => lv_pure ⟨hf, hm⟩

def GroupIn (g : List Node) : Prop := ∀ n ∈ g, InChain n
def RowIn (mg : List (List Node)) : Prop := ∀ g ∈ mg, GroupIn g

theorem group_in (pos r t : Nat) (tp : Node × Node) : Leaves GroupIn (ftsGroupM pos r t tp) := by
  unfold ftsGroupM
  split
  · refine lv_bind (lv_true _) fun hs _ => lv_pure fun x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact inChain_smValue _ j
  · exact lv_mono (lv_seq' (P := InChain) 0 _ _ fun _ =>
      by rw [map_eq_bind_pure_comp]; exact lv_bind (lv_true _) fun a _ => lv_pure (Corr.inChain_chainNodeOf a)) fun _ h => h.2

theorem row_in (pos U r : Nat) (tops : List (Node × Node)) : Leaves RowIn (ftsMergeRowM pos U r tops) :=
  lv_mono (lv_seq' [] _ _ fun t => group_in pos r t _) fun _ h => h.2

theorem seedRow_in (n : Nat) (ds : List Nat) : ∀ x ∈ seedRow n ds, InStep1 x := by
  induction n generalizing ds with
  | zero => simp [seedRow]
  | succ n ih =>
    cases n with
    | zero => simpa [seedRow] using seed_in (BitVec.ofNat 128 (ds.headD 0))
    | succ n =>
      rw [seedRow]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact seed_in _
      · exact ih _ x hx


theorem rowProgram (n : Nat) (a : OracleComp HashSpec (List (BitVec 256))) :
    Leaves (fun xs => ∀ x ∈ xs, InStep1 x) (a >>= fun xs => pure (seedRow n (seedDiffs xs))) :=
  lv_bind (lv_true a) fun xs _ => lv_pure (seedRow_in n (seedDiffs xs))

theorem seeds_in (seed : BitVec 128) (pos r : Nat) :
    Leaves (fun xs => ∀ x ∈ xs, InStep1 x) (if r = 14 then ftsSeedsM seed pos else pure []) := by
  split
  · unfold ftsSeedsM
    exact rowProgram 2048 _
  · exact lv_pure (by simp)

theorem ftsLeaves_in (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x) (pos r ow : Nat)
    (tops : List (Node × Node)) (mg : List (List Node)) (hm : RowIn mg) (e : Nat) :
    Leaves (fun xs => ∀ x ∈ xs, InChain x.1 ∧ InStep1 x.2) (ftsLeavesM seeds pos r ow tops mg e) := by
  unfold ftsLeavesM
  split
  · exact lv_mono (lv_seq' 0 _ _ fun i => ftsGuard_in _ _ _ _ _ (getD_in (chain_step1 zero_chain) hs _)) fun _ h => h.2
  split
  · refine lv_pure fun x hx => ?_
    obtain ⟨i,_,rfl⟩ := List.mem_map.1 hx
    refine ⟨getD_in zero_chain ?_ _,chain_step1 zero_chain⟩
    by_cases h : smGroup r ow i < mg.length
    · rw [← List.getElem_eq_getD (h:=h)]; exact hm _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; simp
  · exact lv_mono (lv_seq' 0 _ _ fun j => lv_bind (lv_true _) fun a _ =>
      lv_pure ⟨Corr.inChain_chainNodeOf a,chain_step1 zero_chain⟩) fun _ h => h.2

theorem ftsNode_in (pos r ow d idx : Nat) (a b : Node) : Leaves InChain (ftsNodeM pos r ow d idx 0 a b) :=
  lv_bind (lv_true _) fun v _ => lv_pure (Corr.inChain_chainNodeOf v)

def edgeN (r d : Nat) := d - if r = 0 then 2 else 0

theorem ftsClimb_in (pos r ow lf : Nat) (ds : List Nat) : ∀ d cur, (∀ x ∈ cur, InChain x) →
    (r = 14 → d ≤ 2) → (r = 0 → 3 ≤ d) →
    Leaves (fun o => o.2.length = edgeN r d ∧ ∀ x ∈ o.2, InChain x) (ftsClimbM pos r ow lf ds d cur)
  | 0, _, _, _, _ => lv_pure ⟨by simp [edgeN],by simp⟩
  | d+1,cur,h,hd,h0 => by
    rw [ftsClimbM]
    refine lv_bind (lv_seq' 0 _ _ fun j => ftsSave_in _ _ _ _ _ _ _ (getD_in zero_chain h j)
      fun h' => by have := hd h'.1; omega) fun ch hch => ?_
    have ed : ∀ i, InChain (ch.getD i 0).2 := by
      intro i
      by_cases hi : i < ch.length
      · rw [← List.getElem_eq_getD (h:=hi)]; exact (hch.2 _ (List.getElem_mem hi)).2
      · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; exact zero_chain
    split
    · refine lv_pure ⟨by simp only [edgeN,List.length_singleton]; split <;> omega,?_⟩
      intro x hx; rw [List.mem_singleton.1 hx]; exact ed _
    refine lv_bind (lv_seq' 0 _ _ fun _ => ftsNode_in _ _ _ _ _ _ _) fun nxt hn =>
      lv_bind (ftsClimb_in pos r ow lf ds d nxt hn.2 (by omega) (by omega)) fun o ho =>
        lv_pure ⟨?_,fun x hx => ?_⟩
    · simp only [List.length_append,List.length_singleton,ho.1,edgeN]; split <;> omega
    · rcases List.mem_append.1 hx with hx | hx
      · exact ho.2 x hx
      · rw [List.mem_singleton.1 hx]; exact ed _

theorem ftsOwner_in (seeds : List Node) (hs : ∀ x ∈ seeds, InStep1 x) (pos r : Nat) (tops : List (Node × Node)) (mg : List (List Node)) (hm : RowIn mg) (lf : Nat) (ds : List Nat) (ow : Nat) :
    Leaves (fun o => InStep1 o.2.1 ∧ o.2.2.length = edgeN r (roundL r) ∧ ∀ x ∈ o.2.2, InChain x) (ftsOwnerM seeds pos r tops mg lf ds ow) := by
  refine lv_bind (ftsLeaves_in seeds hs _ _ _ _ mg hm _) fun L hL => lv_bind (ftsClimb_in _ _ _ _ _ _ _ ?_ ?_ ?_) fun o ho => lv_pure ⟨?_, ho⟩
  · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hL y hy).1
  · rintro rfl; decide
  · rintro rfl; decide
  · change InStep1 (L.getD lf 0).2
    by_cases hi : lf < L.length
    · rw [← List.getElem_eq_getD (h := hi)]; exact (hL _ (List.getElem_mem hi)).2
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact chain_step1 zero_chain

/-- Owners of the digest lie below the owner counts (`CodeW` owners). -/
theorem gd_owner_lt (gd : GoodDigest) {r : Nat} (_hr : r < 15) : gd.owner r < nOwners gd.pos.U r := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U
    have : gd.pos.uLog = 4 ∨ gd.pos.uLog = 5 ∨ gd.pos.uLog = 6 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> omega
    rcases this with h | h | h <;> rw [h] <;> decide
  obtain ⟨h0, h1, h2⟩ := CodeW.Mean.owner_lt hU gd.ch
  unfold GoodDigest.owner nOwners
  rcases r with _ | _ | r
  · simpa using h0
  · rw [if_neg (by omega), if_pos rfl]; exact lt_min h1 (h2 1)
  · rw [if_neg (by omega), if_neg (by omega)]; exact h2 _

/-- Edges of the first `n` rounds. -/
def eLen : Nat → Nat
  | 0 => 0
  | r + 1 => eLen r + edgeN r (roundL r)

theorem lv_ite_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {c : Prop} [Decidable c]
    {a b : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (h : Leaves P (if c then a else b)) (hf : ∀ x, P x → Leaves Q (f x)) :
    Leaves Q (if c then a >>= f else b >>= f) := by
  split_ifs at * <;> exact lv_bind h hf

theorem ftsRounds_in (seed : BitVec 128) (gd : GoodDigest) : ∀ n tops, n ≤ 15 →
    Leaves (fun o => InStep1 o.2.1 ∧ o.2.2.length = eLen n ∧ ∀ x ∈ o.2.2, InChain x) (ftsRoundsM seed gd n tops)
  | 0, _, _ => lv_pure ⟨chain_step1 zero_chain, rfl, fun _ h => by cases h⟩
  | r + 1, tops, hn => by
    rw [ftsRoundsM]
    refine lv_ite_bind (seeds_in seed gd.pos.nat r) fun seeds hs => lv_bind (row_in gd.pos.nat gd.pos.U r tops) fun mg hm => ?_
    refine lv_bind (lv_seq' ([], 0, []) _ _ fun ow => ftsOwner_in seeds hs gd.pos.nat r tops mg hm (gd.ch.leaf r) (gd.ch.digits r) ow) fun os hos => ?_
    have ho : gd.owner r < os.length := hos.1 ▸ gd_owner_lt gd (r := r) (by omega)
    have hq := hos.2 _ (List.getElem_mem ho)
    rw [List.getElem_eq_getD ([], 0, [])] at hq
    refine lv_bind (ftsRounds_in seed gd r _ (by omega)) fun t ht => lv_pure ⟨?_, ?_, ?_⟩
    · dsimp only; split
      · exact hq.1
      · exact ht.1
    · simp only [List.length_append, ht.2.1, hq.2.1, eLen]
    · intro x hx; rcases List.mem_append.1 hx with hx | hx
      · exact ht.2.2 x hx
      · exact hq.2.2 x hx

/-! ### Guard openings and the owner path -/

theorem fWay (nd : Nat) : ∀ (u d i : Nat) (bs : List Bool), bs.length = u+2 →
    wayR (shape 4 nd u d i) bs = some (mNonce 4)
  | 0,d,i,a::b::[],_ => by cases a <;> cases b <;> rfl
  | 0,_,_,[],h => by simp at h
  | 0,_,_,_::[],h => by simp at h
  | 0,_,_,_::_::_::_,h => by simp at h
  | _+1,_,_,[],h => by simp at h
  | u+1,d,i,a::bs,h => by
    simp only [shape,ne_eq,not_true_eq_false,false_and,if_false,wayR]
    cases a <;> exact fWay nd u _ _ bs (by simp at h; omega)

def Value (k : Nat) (v m : Node) : Prop := if k < 2 then InChain m else InMerkle v

theorem value {k : Nat} {t : Tr} {x : VT} (h : FFit k t x) : Value k x.val x.mid := by
  cases k with
  | zero => cases t <;> cases x <;> first | exact h.elim | exact h.2.2
  | succ k =>
    cases t <;> cases x <;> try exact h.elim
    cases k
    · exact h.1.2
    · exact h.1

structure RouteOk (n : Nat) (o : List Node × Nat) (ms : List Node) : Prop where
  nonce : o.2 < mNonce 4
  len : o.1.length = n
  saved : ms.length = n
  vals : ∀ k < n, Value k (o.1.getD k 0) (ms.getD k 0)

theorem RouteOk.snoc {n : Nat} {o : List Node × Nat} {ms : List Node} {z m : Node}
    (h : RouteOk n o ms) (hz : Value n z m) :
    RouteOk (n+1) (o.1 ++ [z],o.2) (ms ++ [m]) := by
  refine ⟨h.nonce,by simp [h.len],by simp [h.saved],fun k hk => ?_⟩
  have push (xs : List Node) (a : Node) (hl : xs.length = n) :
      (xs ++ [a]).getD k 0 = if k < n then xs.getD k 0 else a := by
    by_cases h' : k < n
    · rw [if_pos h',List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]; rfl
    · rw [if_neg h',List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),show k-xs.length = 0 by omega]; rfl
  dsimp only
  rw [push _ _ h.len,push _ _ h.saved]
  split
  · exact h.vals k (by omega)
  · obtain rfl : k = n := by omega
    exact hz

theorem routeOk : ∀ {k : Nat} {t : Tr} {x : VT} {bs : List Bool}, FFit k t x →
    wayR t bs = some (mNonce 4) → RouteOk k (x.path bs) (x.openings bs)
  | 0, .tip _, .low .., [],h,w => by
    rw [wayR] at w; cases w; exact ⟨h.2.1,rfl,rfl,by simp⟩
  | 0, .tip _, .low .., _::_,_,w => by cases w
  | 0, .join .., _,_,h,_ => h.elim
  | 0, .tip _, .up ..,_,h,_ => h.elim
  | _+1, .tip _, _,_,h,_ => h.elim
  | _+1, .join .., .low ..,_,h,_ => h.elim
  | _+1, .join .., .up ..,[],_,w => by cases w
  | k+1, .join .., .up ..,b::bs,h,w => by
    cases b
    · exact (routeOk h.2.1 (bs:=bs) w).snoc (value h.2.2)
    · exact (routeOk h.2.2 (bs:=bs) w).snoc (value h.2.1)

def savedPath (q : VT × VT) : List Bool → List Node
  | [] => []
  | b::bs => (if b then q.2 else q.1).openings bs

theorem pairRoute {n : Nat} {t : Tr} {q : VT × VT} {bs : List Bool}
    (h : Sr.UO.Guard.FitsPair (n+1) t q) (w : wayR t bs = some (mNonce 4)) :
    ∃ m, RouteOk (n+2) (openPair q bs) (savedPath q bs ++ [m]) := by
  cases t with
  | tip => exact h.elim
  | join b m l r =>
    cases bs with
    | nil => cases w
    | cons a bs =>
      have good : FFit (n+2) (.join b m l r) (.up 0 q.1 q.2 0) := ⟨by simp; decide,h.1,h.2⟩
      exact ⟨(if a then q.1 else q.2).mid,routeOk good (bs:=a::bs) w⟩

theorem open_range (gd : GoodDigest) {p : VT × VT}
    (fit : Sr.UO.Guard.FitsPair (gd.pos.uLog+1) (ftsShape gd.pos.uLog) p)
    {g : Node} {eds : List Node} (hg : InStep1 g) (le : eds.length = 44)
    (he : ∀ x ∈ eds, InChain x) : FtsFine gd.pos.uLog (openFts gd p g eds) := by
  let bs := route gd.pos.uLog (gd.owner 0) ++ route 2 (gd.ch.leaf 0 / 4)
  have len : bs.length = gd.pos.uLog+2 := by simp [bs,route_len]
  obtain ⟨_,ok⟩ := pairRoute fit (fWay (2^gd.pos.uLog) _ 0 0 bs len)
  have hu := uLog_le gd.pos
  have sm : ∀ k < 2, InChain ((savedPath p bs).getD k 0) := by
    intro k hk
    have h := ok.vals k (by omega)
    have hlen := ok.saved
    rw [List.length_append,List.length_singleton] at hlen
    rw [Value,if_pos hk,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)] at h
    exact h
  have eq : (openFts gd p g eds).edges = [(savedPath p bs).getD 1 0,(savedPath p bs).getD 0 0] ++ eds := by
    unfold openFts; dsimp only; unfold bs; cases route gd.pos.uLog (gd.owner 0) ++ route 2 (gd.ch.leaf 0 / 4) <;> rfl
  refine ⟨hg,by rw [eq]; simp [le],?_,?_,?_,ok.nonce⟩
  · rw [eq]; simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    rintro x ((rfl|rfl)|h)
    exacts [sm _ (by decide),sm _ (by decide),he _ h]
  · change ((openPair p bs).1.drop 2).length = _
    rw [List.length_drop,ok.len]; omega
  · intro x hx
    change x ∈ (openPair p bs).1.drop 2 at hx
    obtain ⟨j,hj,rfl⟩ := mem_getD (d:=0) hx
    rw [List.length_drop,ok.len] at hj
    have h := ok.vals (2+j) (by omega)
    rw [Value,if_neg (by omega)] at h
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop] using h

theorem ftsFineU (seed : BitVec 128) (gd : GoodDigest) (up : Node) :
    PathInv (fun r => ∀ f ds, r = some (f,ds) → FtsFine gd.pos.uLog f)
      (ftsOfferU (againU fullUP) seed gd up) := by
  change Leaves _ (ftsOfferU (againU fullUP) seed gd up)
  unfold ftsOfferU
  have bound : ROUNDS ≤ 15 := by decide
  have el : eLen ROUNDS = 44 := by decide
  generalize ROUNDS = n at bound el ⊢
  have rounds := ftsRounds_in seed gd n [] bound
  generalize ftsRoundsM seed gd n [] = a at rounds ⊢
  refine lv_bind rounds fun o ho => ?_
  dsimp only
  unfold againU
  rw [bind_assoc]
  refine lv_bind (Sr.UO.Guard.full_fts _ _ _ _ _ _ _) fun t ht => ?_
  cases t with
  | none => rw [pure_bind]; exact lv_pure (by simp)
  | some t =>
    obtain ⟨p,a⟩ := t
    rw [bind_assoc]
    refine lv_bind (lv_true _) fun _ _ => ?_
    rw [pure_bind]
    refine lv_pure fun f ds h => ?_
    cases h
    exact open_range gd (ht p a rfl) ho.1 (ho.2.1.trans el) ho.2.2
/-! ### The signature -/

section
variable {t3 : Scheme.Top} {gd : GoodDigest} (r : MRVal) {f : FtsOut} {o : Nat → LayerOut} (hf : FtsFine gd.pos.uLog f) (ho : ∀ l < 4, Fine t3 gd.pos l (o l))

include ho in
theorem blkLen {l : Nat} (hl : l < 4) : (blk o l).length = layLen gd.pos l := by
  have e := (ho l hl).pl
  unfold blk layLen
  split_ifs with h3
  · subst h3; rw [List.length_dropLast, List.length_drop, e]
  · rw [List.length_drop, e]; omega
include ho in
theorem blkGetD {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (blk o l).getD j 0 = (o l).path.getD (j + 1) 0 := by
  have e := blkLen ho hl
  have e2 : (blk o l).getD j 0 = ((o l).path.drop 1).getD j 0 := by
    unfold blk at e ⊢
    split_ifs at e ⊢ with h3
    · subst h3
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_dropLast, List.getD_eq_getElem]
    · rfl
  rw [e2]; simp [List.getD_eq_getElem?_getD]

include hf ho in
theorem sentLay {l : Nat} (hl : l < 4) {j : Nat} (hj : j < layLen gd.pos l) : (sentNodes f o).getD (laySlot gd.pos l + j) 0 = (o l).path.getD (j + 1) 0 := by
  rw [sent_eq, block_getD 0 _ (blk o) (laySlot gd.pos) (layLen gd.pos) hf.pl (fun _ _ => rfl) (fun l hl => blkLen ho hl) hl hj, blkGetD ho hl hj]
include hf in
theorem sentFts {j : Nat} (hj : j < gd.pos.uLog) : (sentNodes f o).getD j 0 = f.path.getD j 0 := by
  rw [sent_eq]; simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [hf.pl]; exact hj)

include hf in
theorem sigEdge {i : Nat} (hi : i < 46) : (mkSig r gd.pos f o).chainLike (1 + i) = f.edges.getD i 0 := by
  have hn : i < N_CHAINS := hi.trans (by decide)
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [Nat.add_sub_cancel_left]
  simp only [List.append_assoc]
  exact List.getD_append _ _ _ _ (by rw [hf.el]; exact hi)
include hf ho in
theorem sigChain {l : Nat} (hl : l < 4) {c : Nat} (hc : c < htL l) : (mkSig r gd.pos f o).chainLike (1 + htChainOff l + c) = (o l).chains.getD c 0 := by
  have hoff : ∀ l < 4, htChainOff l + htL l ≤ N_CHAINS := by decide
  have hn : htChainOff l + c < N_CHAINS := lt_of_lt_of_le (Nat.add_lt_add_left hc _) (hoff l hl)
  have e := block_getD 0 f.edges (fun l => (o l).chains) htChainOff htL hf.el (fun _ _ => rfl) (fun l hl => (ho l hl).ch.1) hl hc
  unfold ParsedSig.chainLike
  rw [if_neg (by omega), dif_pos (by omega)]
  unfold mkSig
  dsimp only
  rw [show 1 + htChainOff l + c - 1 = htChainOff l + c by omega]
  exact e

include hf ho in
theorem sent_in : ∀ x ∈ sentNodes f o, InMerkle x := fun x hx => by
  have hb : ∀ l < 4, ∀ x ∈ blk o l, InMerkle x := fun l hl x hx => by
    unfold blk at hx
    split_ifs at hx with h3
    · exact (ho 3 (by decide)).path x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
    · exact (ho l hl).path x (List.mem_of_mem_drop hx)
  rw [sent_eq] at hx
  simp only [List.mem_append] at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  exacts [hf.p x hx, hb 0 (by decide) x hx, hb 1 (by decide) x hx, hb 2 (by decide) x hx, hb 3 (by decide) x hx]

include hf ho in
theorem sig_encodable : Encodable (mkSig r gd.pos f o) := by
  have hT : InMerkle ((o 3).path.getLastD 0) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD]
    exact getD_in (by decide) (ho 3 (by decide)).path _
  refine ⟨fun l => (ho _ l.isLt).ctr, fun t => ?_, authTop_rem hT,
    fun l => auth0_rem l.isLt (ho _ l.isLt).a0, hf.g, fun i => ?_, fun j => ?_⟩
  · change (if t.val < 4 then (o t.val).nonce else f.nonce) < _
    split_ifs with ht
    · exact (ho _ ht).nonce
    · rw [show t.val = 4 by omega]; exact hf.n
  · refine getD_in zero_chain (fun x hx => ?_) _
    simp only [List.mem_append] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    exacts [hf.e x hx, (ho 0 (by decide)).ch.2 x hx, (ho 1 (by decide)).ch.2 x hx, (ho 2 (by decide)).ch.2 x hx, (ho 3 (by decide)).ch.2 x hx]
  · have h := getD_in (by decide) (sent_in hf ho) j.val
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq h (Nat.mul_comm _ _))

end

theorem chain_cases : ∀ i < 132, i < 46 ∨ ∃ l < 4, ∃ c < htL l, i = htChainOff l + c := by decide +kernel
/-- Where a path node comes from. -/
theorem node_cases (p : HTPos) {j : Nat} (hj : j < 36) : j < p.uLog ∨ ∃ l < 4, ∃ i < layLen p l, j = laySlot p l + i := by
  have h4 : laySlot p 4 = 36 := Bind2.laySlot_four p
  by_cases h0 : j < laySlot p 0
  · exact Or.inl h0
  refine Or.inr ?_
  simp only [laySlot] at h4 h0
  by_cases h1 : j < laySlot p 1
  · exact ⟨0, by decide, j - laySlot p 0, by simp only [laySlot] at *; omega, by simp only [laySlot] at *; omega⟩
  by_cases h2 : j < laySlot p 2
  · exact ⟨1, by decide, j - laySlot p 1, by simp only [laySlot] at *; omega, by simp only [laySlot] at *; omega⟩
  by_cases h3 : j < laySlot p 3
  · exact ⟨2, by decide, j - laySlot p 2, by simp only [laySlot] at *; omega, by simp only [laySlot] at *; omega⟩
  · exact ⟨3, by decide, j - laySlot p 3, by simp only [laySlot] at *; omega, by simp only [laySlot] at *; omega⟩

/-- Memory of a successful attempt. -/
theorem sig_inMem {t3 : Scheme.Top} {gd : GoodDigest} {r : MRVal} {f : FtsOut} {o : Nat → LayerOut} (hf : FtsFine gd.pos.uLog f) (ho : ∀ l < 4, Fine t3 gd.pos l (o l)) {s : MachineState}
    (h0 : s.getMem ADDR_R97 = r.extractLsb' 0 64) (h1 : s.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64)
    (hc : W2At s ADDR_CARRY (authTopStrip ((o 3).path.getLastD 0)).1) (hg : FtsInMem s gd f) (hl : ∀ l < 4, LayerInMem s gd.pos l (o l)) :
    PackMem s (mkSig r gd.pos f o) (sentNodes f o) where
  r0 := h0
  r1 := h1
  ctr l h := by rw [dif_pos h]; exact (hl l h).ctr
  top := hc
  carried l h := by unfold ParsedSig.carried; rw [dif_pos h]; exact (hl l h).rem
  chains i hi := by
    cases i with
    | zero => exact hg.guard
    | succ i =>
      rw [Nat.add_comm i 1]
      rcases chain_cases i (by omega) with h | ⟨l, hl', c, hc, h⟩
      · rw [sigEdge r hf h]; exact hg.edges i h
      · rw [h, ← Nat.add_assoc, sigChain r hf ho hl' hc]; exact (hl l hl').chains c hc
  nonce t ht := by
    have e : (mkSig r gd.pos f o).non t = if t < 4 then (o t).nonce else f.nonce := by unfold ParsedSig.non; rw [dif_pos ht]; rfl
    rw [e]; split_ifs with h
    · exact (hl t h).nonce
    · rw [show t = 4 by omega]; exact hg.nonce
  nodes j hj := by
    rcases node_cases gd.pos hj with h | ⟨l, hl', i, hi, h⟩
    · rw [sentFts hf h]; exact hg.path j h
    · rw [h, sentLay hf ho hl' hi]; exact (hl l hl').path i (by unfold layLen at hi; omega)

end ShrincsGolfCandidate.S2769.Machine.SgTop
