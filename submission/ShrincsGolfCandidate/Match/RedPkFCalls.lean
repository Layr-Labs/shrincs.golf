-- Modified 2026-12-18 by Kasimir to track the paired program and signer history.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPkELaw
import ShrincsGolfCandidate.Match.RedPkGAns
import ShrincsGolfCandidate.Match.RedPkB4
set_option debug.skipKernelTC true

/-! Relabeling the inputs of a search. Moving a hidden absorbing end
changes the fixed leaf address. Moving a hidden depth-three end changes
the addresses of the three eighth variants. In both cases the physical
first-read indices, the lengths of the charged tapes and the VT results
are preserved, including on failure. -/
namespace ShrincsGolfCandidate.S2769.Red.PkF
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2795.Red (decodeBy_spec decodeBy_none)
open ShrincsGolfCandidate.S2795.Wire (queryTag)
open Memo

structure Tip where
  p : PosN
  i : Nat
  n : Nat
  hi : i < 8 * posU p.val
  hn : n < mNonce 4

def Tip.node (a : Tip) (v : CircuitVals) : NodeCall :=
  let ab := (ownerTops v a.p).getD a.i 0
  ⟨.fts a.p,0,a.i,a.n,ab.1,ab.2⟩

theorem Tip.ok (a : Tip) (v : CircuitVals) : (a.node v).Ok := by
  refine ⟨⟨Nat.zero_lt_succ _,?_⟩,a.hn,?_⟩
  · change a.i < 2 ^ (posULog a.p.val + 3 - 0)
    rw [Nat.sub_zero,pow_add,Nat.mul_comm]; exact a.hi
  · change (STree.fts a.p).inputs 0 a.i = none → _
    rw [STree.inputs,dif_pos ⟨rfl,a.hi⟩]
    simp

theorem Tip.inj {a b : Tip} {v u : CircuitVals} (h : (a.node v).q = (b.node u).q) :
    a = b := by
  have he := PkACD.nodeCall_inj (a.ok v) (b.ok u) h
  obtain ⟨p,i,n,_,_⟩ := a
  obtain ⟨p',i',n',_,_⟩ := b
  simp only [Tip.node,NodeCall.mk.injEq,STree.fts.injEq] at he
  obtain ⟨rfl,_,rfl,rfl,_⟩ := he
  rfl

def Stable (q : Query) : Prop :=
  frame q = none ∧ ∀ c, nodeFrame q = some c → c.k ≠ 0

theorem Stable.apart {q : Query} (h : Stable q) (a : Tip) (v : CircuitVals) :
    q ≠ (a.node v).q := by
  rintro rfl
  exact h.2 _ (PkG.nodeFrame_q (a.ok v)) rfl

theorem stable_node (c : NodeCall) (h : c.Ok) (hk : c.k ≠ 0) : Stable c.q :=
  ⟨PkG.frame_node h, fun _ e => by rw [← Option.some.inj ((PkG.nodeFrame_q h).symm.trans e)]; exact hk⟩

theorem stable_guard (g : GuardRead) : Stable g.q :=
  ⟨g.frame_none,fun _ e => by rw [(PkG.guard_apart g).1] at e; cases e⟩

theorem stable_msg (f : WotsLeaf) (x y : Node) : Stable (msgQ f x y) := by
  obtain ⟨hf,hn,_⟩ := PkG.no_circuit (show queryTag (msgQ f x y) ≠ 0 by
    rw [Unsent4.msg_tag]; decide)
  exact ⟨hf,fun _ e => by rw [hn] at e; cases e⟩

/-- Only stream keys are part of this relation. Fixed leaves are handled
at a read and do not enter either stream. -/
inductive Move (v u : CircuitVals) : Query → Query → Prop
  | same {q} (h : Stable q) : Move v u q q
  | tip (a : Tip) : Move v u (a.node v).q (a.node u).q

variable {v u : CircuitVals} {q r s t : Query}
theorem Move.symm (e : Move v u q r) : Move u v r q := by
  cases e with
  | same h => exact .same h
  | tip a => exact .tip a

theorem Move.functional (e : Move v u q r) (d : Move v u s t) (h : q = s) : r = t := by
  cases e with
  | same he =>
    cases d with
    | same => exact h
    | tip a => exact (he.apart a _ h).elim
  | tip a =>
    cases d with
    | same hd => exact (hd.apart a _ h.symm).elim
    | tip b => rw [Tip.inj h]

theorem Move.fixed (e : Move v u q r) : fixedLeaf v q = none := by
  cases e with
  | same h => simp [fixedLeaf,h.1]
  | tip a => simp [fixedLeaf,PkG.frame_node (a.ok v)]

abbrev Keys (v u : CircuitVals) := List.Forall₂ (Move v u)

variable {ks js : List Query}

theorem lookup (e : Keys v u ks js) (q r : Query)
    (test : ∀ s t, Move v u s t → (s = q ↔ t = r)) :
    (q ∈ ks ↔ r ∈ js) ∧ ks.idxOf q = js.idxOf r := by
  induction e with
  | nil => simp
  | @cons s t ks js h _ ih =>
    have hh := test s t h
    have hh' : q = s ↔ r = t := by rw [eq_comm,hh,eq_comm]
    have hb : (s == q) = (t == r) := Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,hh])
    simp only [List.mem_cons,List.idxOf_cons,hb,hh',ih.1,ih.2,iff_self,and_self]

theorem Move.match_key (e : Move v u q r) (s t) (h : Move v u s t) : s = q ↔ t = r :=
  ⟨h.functional e,h.symm.functional e.symm⟩

inductive Read (v u : CircuitVals) : Query → Query → Prop
  | fixed {q r : Query} {a : Raw} (h : fixedLeaf v q = some a) (e : fixedLeaf u r = some a)
      (same : Leak.slot v q = Leak.slot u r) :
      Read v u q r
  | key {q r : Query} (h : Move v u q r) : Read v u q r

theorem snoc (e : Keys v u ks js) (h : Move v u q r) : Keys v u (ks ++ [q]) (js ++ [r]) := by
  induction e with
  | nil => exact .cons h .nil
  | cons h' _ ih => exact .cons h' ih

theorem Read.step (h : Read v u q r) (e : Keys v u ks js) (f : Nat → Raw) :
    answer (fixedLeaf v) f ks q = answer (fixedLeaf u) f js r ∧
    Keys v u (Memo.insert (fixedLeaf v) ks q) (Memo.insert (fixedLeaf u) js r) := by
  cases h with
  | fixed ha hb _ => simpa [answer,Memo.insert,ha,hb] using e
  | key hm =>
    obtain ⟨he,hi⟩ := lookup e _ _ hm.match_key
    simp only [answer,Memo.insert,hm.fixed,hm.symm.fixed,hi,Option.isSome_none,
      Bool.false_or,List.contains_iff_mem,he,true_and]
    split
    · exact e
    · exact snoc e hm

inductive Aligned (v u : CircuitVals) {α : Type} :
    OracleComp HashSpec α → OracleComp HashSpec α → Prop
  | done (x : α) : Aligned v u (pure x) (pure x)
  | ask {q r : Query} {g g' : Raw → OracleComp HashSpec α} (e : Read v u q r)
      (h : ∀ a, Aligned v u (g a) (g' a)) :
      Aligned v u (hQuery q >>= g) (hQuery r >>= g')

variable {α β : Type} {m m' : OracleComp HashSpec α}

theorem Aligned.bind {g g' : α → OracleComp HashSpec β} (hm : Aligned v u m m')
    (hg : ∀ a, Aligned v u (g a) (g' a)) : Aligned v u (m >>= g) (m' >>= g') := by
  induction hm with
  | done x => exact hg x
  | ask he _ ih =>
    rw [bind_assoc,bind_assoc]
    exact .ask he ih

theorem Aligned.run (h : Aligned v u m m') (f : Nat → Raw) (e : Keys v u ks js) :
    let a := Memo.run (fixedLeaf v) f m ks
    let b := Memo.run (fixedLeaf u) f m' js
    a.out = b.out ∧ Keys v u a.keys b.keys ∧ a.tape.length = b.tape.length := by
  induction h generalizing ks js with
  | done => exact ⟨rfl,e,rfl⟩
  | @ask q r g g' h _ ih =>
    obtain ⟨he,hi⟩ := h.step e f
    dsimp only [hQuery]
    erw [Memo.query,Memo.query]
    dsimp only [List.length_cons]
    rw [he]
    obtain ⟨h1,h2,h3⟩ := ih _ hi
    exact ⟨h1,h2,congrArg Nat.succ h3⟩


theorem slot_raw (v : CircuitVals) (q : Query) :
    fixedLeaf v q = (Leak.slot v q).map v.av := by
  have he := Leak.slot_eq v v.av q
  rwa [refresh_self] at he

theorem slot_canonical (v : CircuitVals) (l : Fin 4) (tr : TreeN l.val)
    (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) :
    Leak.slot v (canonicalQuery v (.htLeaf l tr lf n)) = some (.htLeaf l tr lf n) := by
  rw [Leak.slot,canonicalQuery,PkG.frame_siteQuery _ _ (List.length_map _) rfl rfl]
  exact if_pos rfl

theorem slot_ask (v : CircuitVals) (l : Fin 4) (tr : TreeN l.val)
    (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) :
    Leak.slot v (Fold.wireFoldLeaf l.val tr.val lf.val n.val (leafVals v l tr |>.getD lf.val [])) =
      some (.htLeaf l tr lf n) := by
  have e : (leafVals v l tr).getD lf.val [] =
      (parents (.htLeaf l tr lf n)).map (labelNode v) := by
    simp [leafVals,List.getD_eq_getElem?_getD,parents]
  rw [e]
  exact slot_canonical v l tr lf n

theorem Read.slot (e : Read v u q r) : Leak.slot v q = Leak.slot u r := by
  cases e with
  | fixed _ _ he => exact he
  | key hm =>
    have hv := hm.fixed
    have hu := hm.symm.fixed
    rw [slot_raw,Option.map_eq_none_iff] at hv hu
    exact hv.trans hu.symm

/-- Aligned searches read the same sequence of logical leaf cells.
This includes the leaves they examined and subsequently rejected. -/
theorem Aligned.slots (h : Aligned v u m m') (f : Nat → Raw) (e : Keys v u ks js) :
    (Memo.run (fixedLeaf v) f m ks).tape.map (Leak.slot v) =
    (Memo.run (fixedLeaf u) f m' js).tape.map (Leak.slot u) := by
  induction h generalizing ks js with
  | done => rfl
  | @ask q r g g' h _ ih =>
    obtain ⟨he,hi⟩ := h.step e f
    dsimp only [hQuery]
    erw [Memo.query,Memo.query]
    dsimp only
    rw [List.map_cons,List.map_cons]
    rw [he,h.slot,ih _ hi]

section
variable {c d : Ctx}

def Cover (v u : CircuitVals) (c d : Ctx) : Tr → Nat → Nat → Prop
  | .tip r, k, i =>
    (∀ n < r, Read v u (c.ask k i n (c.lv k i).1 (c.lv k i).2)
      (d.ask k i n (d.lv k i).1 (d.lv k i).2)) ∧
    ∀ x, Aligned v u (c.finish k i x) (d.finish k i x)
  | .join _ _ l r, k, i =>
    (∀ a b, Read v u (c.ask k i 0 a b) (d.ask k i 0 a b)) ∧
    (∀ x, Aligned v u (c.finish k i x) (d.finish k i x)) ∧
    Cover v u c d l (k-1) (2*i) ∧ Cover v u c d r (k-1) (2*i+1)

def CoverTop (v u : CircuitVals) (c d : Ctx) : Tr → Nat → Prop
  | .tip _, _ => True
  | .join _ _ l r, k => Cover v u c d l (k-1) 0 ∧ Cover v u c d r (k-1) 1

abbrev Next := St → OracleComp HashSpec (Option VT × St)

theorem fill {b : Nat} {l l' r r' : Next} (hl : ∀ s, Aligned v u (l s) (l' s))
    (hr : ∀ s, Aligned v u (r s) (r' s)) :
    ∀ n H, Aligned v u (fillM b l r n H) (fillM b l' r' n H)
  | 0,_ => .done _
  | n+1,H => by
    rw [fillM,fillM]
    split_ifs
    · exact .done _
    · refine (hl _).bind fun y => ?_
      obtain ⟨_|x,l⟩ := y
      · exact .done _
      · exact fill hl hr n _
    · refine (hr _).bind fun y => ?_
      obtain ⟨_|x,r⟩ := y
      · exact .done _
      · exact fill hl hr n _

theorem pull : ∀ tr k i, Cover v u c d tr k i →
    ∀ s, Aligned v u (nextM c tr k i s) (nextM d tr k i s) := by
  intro tr
  induction tr with
  | tip r =>
    intro k i h s
    cases s with
    | tip seen =>
      rw [nextM,nextM]
      split
      · rename_i hn
        exact .ask (h.1 _ hn) fun a => (h.2 a).bind fun _ => .done _
      · exact .done _
    | join => exact .done _
  | join b n l r il ir =>
    intro k i h s
    cases s with
    | tip => exact .done _
    | join seen L R xs ys q =>
      rw [nextM,nextM]
      split
      · refine Aligned.bind (fill (il _ _ h.2.2.1) (ir _ _ h.2.2.2) _ _) fun y => ?_
        obtain ⟨ok,H⟩ := y
        dsimp only
        split
        · exact .ask (h.1 _ _) fun a => (h.2.1 a).bind fun _ => .done _
        · exact .done _
      · exact .done _

theorem add {k i : Nat} (h : ∀ a b, Read v u (c.ask k i 0 a b) (d.ask k i 0 a b)) :
    ∀ ps m, Aligned v u (addM c k i ps m) (addM d k i ps m)
  | [],_ => .done _
  | p :: ps,m => by
    rw [addM,addM]
    split
    · exact add h ps _
    · exact .ask (h _ _) fun _ => add h ps _

theorem loop {f g : α → OracleComp HashSpec β} :
    ∀ xs, (∀ a ∈ xs, Aligned v u (f a) (g a)) → Aligned v u (forL f xs) (forL g xs)
  | [],_ => .done _
  | x :: xs,h => (h x List.mem_cons_self).bind fun _ =>
    Aligned.bind (loop xs (fun a ha => h a (List.mem_cons_of_mem _ ha))) fun _ => .done _

theorem batch : ∀ tr k i, Cover v u c d tr k i →
    ∀ s, Aligned v u (batchM c tr k i s) (batchM d tr k i s)
  | .tip _,_,_,h,.tip _ => by
    rw [batchM,batchM]
    refine Aligned.bind (loop _ fun n hn => ?_) fun _ => .done _
    exact .ask (h.1 n (List.mem_range.mp (List.mem_of_mem_drop hn))) fun _ => .done _
  | .join _ _ l r,_,_,h,.join .. => by
    rw [batchM,batchM]
    exact (batch l _ _ h.2.2.1 _).bind fun _ =>
      (batch r _ _ h.2.2.2 _).bind fun _ => (add h.1 _ _).bind fun _ => .done _
  | .tip _,_,_,_,.join .. => .done _
  | .join ..,_,_,_,.tip _ => .done _

theorem search {tr : Tr} {k : Nat} (h : CoverTop v u c d tr k) :
    Aligned v u (searchM c tr k) (searchM d tr k) := by
  cases tr with
  | tip => exact .done _
  | join b n l r =>
    rw [searchM,searchM]
    refine Aligned.bind (fill (pull l _ _ h.1) (pull r _ _ h.2) _ _) fun y => ?_
    obtain ⟨ok,H⟩ := y
    dsimp only
    split
    · exact .done _
    · exact (batch l _ _ h.1 _).bind fun _ => (batch r _ _ h.2 _).bind fun _ => .done _

theorem offers (A : Judge) (b : Nat) {l r : Tr} {k : Nat}
    (hl : Cover v u c d l (k-1) 0) (hr : Cover v u c d r (k-1) 1)
    (ht : ∀ a b, Read v u (c.ask k 0 0 a b) (d.ask k 0 0 a b)) :
    ∀ n j H, Aligned v u (tryM c A restU b l r k n j H) (tryM d A restU b l r k n j H)
  | 0,_,_ => .done _
  | n+1,j,H => by
    rw [tryM,tryM]
    refine Aligned.bind (fill (pull _ _ _ hl) (pull _ _ _ hr) _ _) fun x => ?_
    split
    · exact .done _
    · refine Aligned.ask (ht _ _) fun a => ?_
      split_ifs
      · exact .done _
      · exact .done _
      · exact offers A b hl hr ht n _ _

theorem full {tr : Tr} {k : Nat} (A : Judge) (h : CoverTop v u c d tr k)
    (ht : ∀ a b, Read v u (c.ask k 0 0 a b) (d.ask k 0 0 a b)) :
    Aligned v u (fullU c A tr k) (fullU d A tr k) := by
  cases tr with
  | tip => exact .done _
  | join b n _ _ => exact offers A b h.1 h.2 ht n _ _
end

/-- We resample ends, keeping every leaf answer. -/
def SameLeaves (v u : CircuitVals) : Prop :=
  ∀ l tr lf n, v.av (.htLeaf l tr lf n) = u.av (.htLeaf l tr lf n)

structure Below (v : CircuitVals) (t : STree) (c : Ctx) extends PkG.Below v t c where
  lv : c.lv = (ctxOf v t).lv

section
variable {c d : Ctx} {l : Fin 4} {tr : TreeN l.val}
  (h : ∀ lf n, v.av (.htLeaf l tr lf n) = u.av (.htLeaf l tr lf n))
  (hc : Below v (.ht l tr) c) (hd : Below u (.ht l tr) d)

include h hc hd in
theorem leaf {k i : Nat} (hk : k < htHeight l.val)
    (ht : k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i) (hi : leafAtIdx l.val k i < htN l.val) :
    Cover v u c d (.tip (mNonce l.val)) k i := by
  constructor
  · intro n hn
    rw [hc.ask _ hk,hd.ask _ hk]
    simp only [ctxOf,htCtx,if_pos ht]
    exact .fixed (fixedLeaf_eq v l tr ⟨_,hi⟩ ⟨_,hn⟩)
      ((fixedLeaf_eq u l tr ⟨_,hi⟩ ⟨_,hn⟩).trans (congrArg some (h ..).symm))
      ((slot_ask v l tr ⟨_,hi⟩ ⟨_,hn⟩).trans (slot_ask u l tr ⟨_,hi⟩ ⟨_,hn⟩).symm)
  · rw [hc.finish,hd.finish]; exact fun _ => .done _

include hc hd in
theorem branch {k i : Nat} (hn : (STree.ht l tr).HasNode k i) :
    (∀ a b, Read v u (c.ask k i 0 a b) (d.ask k i 0 a b)) ∧
    ∀ x, Aligned v u (c.finish k i x) (d.finish k i x) := by
  rw [hc.ask _ hn.1,hd.ask _ hn.1,hc.finish,hd.finish]
  have hk : ¬ (k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i) := by obtain ⟨_,_,hi⟩ := hn; omega
  refine ⟨fun a b => ?_, fun _ => .done _⟩
  let z : NodeCall := ⟨.ht l tr,k,i,0,a,b⟩
  have e := stable_node z ⟨hn,Nat.zero_lt_one,fun _ => rfl⟩ (fun e => hk (.inl e))
  simp only [z,NodeCall.q,STree.ask,ctxOf,htCtx,if_neg hk] at e ⊢
  exact .key (.same e)

open PkG (ht_sizes)
include h hc hd

theorem ht_cover :
    ∀ k j i, k+j = htHeight l.val → 0 < j → i < 2^j → (k = 0 → i < htDeep l.val) →
      Cover v u c d (shape l.val (htDeep l.val) k j i) k i
  | 0,j,i,e,hj,hi,hl => by
    have := (ht_sizes l).2.1
    rw [shape,if_neg (show l.val ≠ 4 from l.isLt.ne)]
    exact leaf h hc hd (by omega) (.inl rfl) (by simp only [leafAtIdx,if_true]; exact (hl rfl).trans_le this)
  | k+1,j,i,e,hj,hi,_ => by
    obtain ⟨_,_,hh,hs,h2⟩ := ht_sizes l
    have hp : 2^(j+1) = 2*2^j := pow_succ' _ _
    rw [shape]
    split
    · rename_i he; obtain ⟨_,rfl,he⟩ := he
      rw [show j = htHeight l.val-1 by omega] at hi
      apply leaf h hc hd (by omega) (.inr ⟨rfl,he⟩)
      simp only [leafAtIdx, Nat.one_ne_zero,if_false]; omega
    · rename_i he
      have h' : k = 0 → 2*i < htDeep l.val := fun hk => Nat.lt_of_not_ge (fun ge => he ⟨l.isLt.ne,hk,ge⟩)
      have hb := branch hc hd (k := k+1) (i := i)
        ⟨by omega,by rw [show htHeight l.val - (k+1) = j by omega]; exact hi,by omega⟩
      refine ⟨hb.1,hb.2,?_,?_⟩
      · exact ht_cover k (j+1) _ (by omega) (by omega) (by omega) (by intro hk; have := h' hk; omega)
      · exact ht_cover k (j+1) _ (by omega) (by omega) (by omega) (by intro hk; have := h' hk; omega)

theorem ht_top : CoverTop v u c d (htShape l.val) (htHeight l.val) := by
  obtain ⟨ha,_,hh,_⟩ := ht_sizes l
  obtain ⟨m,hm⟩ : ∃ m, htHeight l.val = m+1 := ⟨htHeight l.val-1,by omega⟩
  rw [htShape,hm,shape,if_neg (by omega)]
  exact ⟨ht_cover h hc hd m 1 0 (by omega) (by decide) (by decide) (by omega),
    ht_cover h hc hd m 1 1 (by omega) (by decide) (by decide) (by omega)⟩
end

section
variable {p : PosN} {c d : Ctx}
  (hc : Below v (.fts p) c) (hd : Below u (.fts p) d)

theorem guards {o j i : Nat} (ho : o < posU p.val) (hj : j < 3)
    (hi : i < 2^(j+1)) : ∀ n st x, st + n ≤ cap 0 j →
      Aligned v u (ftsChainM p.val 0 o j i st n x) (ftsChainM p.val 0 o j i st n x)
  | 0,_,_,_ => .done _
  | n+1,st,x,hn => by
    let a : GuardRead := ⟨p,⟨o,ho⟩,⟨j,hj⟩,⟨i,hi⟩,⟨st,by change st < cap 0 j; omega⟩,x⟩
    exact .ask (.key (.same (stable_guard a))) fun _ => guards ho hj hi n (st+1) _ (by omega)

theorem save {o j i : Nat} (ho : o < posU p.val) (hj : j < 3)
    (hi : i < 2^(j+1)) (x : Node) :
    Aligned v u (ftsChainSaveM 16 p.val 0 o j i 0 x) (ftsChainSaveM 16 p.val 0 o j i 0 x) :=
  Aligned.bind (guards ho hj hi _ _ _ (by rw [show CodeW.capAt 16 o 0 j = cap 0 j from rfl]; omega)) fun _ =>
    Aligned.bind (guards ho hj hi _ _ _ (by rw [show CodeW.capAt 16 o 0 j = cap 0 j from rfl]; omega)) fun _ => .done _

include hc hd

theorem bottom {i : Nat} (hi : i < 8 * posU p.val) :
    Cover v u c d (.tip (mNonce 4)) 0 i := by
  constructor
  · intro n hn
    rw [hc.ask _ (Nat.zero_lt_succ _), hd.ask _ (Nat.zero_lt_succ _),hc.lv,hd.lv]
    exact .key (.tip ⟨p,i,n,hi,hn⟩)
  · rw [hc.finish,hd.finish]
    exact fun _ => save (o:=i/8) (j:=2) (i:=i%8) (Nat.div_lt_of_lt_mul hi)
      (by decide) (Nat.mod_lt i (by decide : 0 < 8)) _

theorem upper {k i : Nat} (hz : 0 < k) (hk : k < posULog p.val + 3)
    (hi : i < 2^(posULog p.val+3-k)) :
    (∀ a b, Read v u (c.ask k i 0 a b) (d.ask k i 0 a b)) ∧
    ∀ x, Aligned v u (c.finish k i x) (d.finish k i x) := by
  rw [hc.ask _ hk, hd.ask _ hk, hc.finish, hd.finish]
  constructor
  · intro a b
    exact .key (.same (stable_node ⟨.fts p,k,i,0,a,b⟩
      ⟨⟨hk,hi⟩,by exact (STree.fts p).nCap_pos,fun _ => rfl⟩ hz.ne'))
  · intro x
    match k with
    | 1 =>
      rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm] at hi
      exact save (o:=i/4) (j:=1) (i:=i%4) (Nat.div_lt_of_lt_mul hi)
        (by decide) (Nat.mod_lt i (by decide : 0 < 4)) _
    | 2 =>
      rw [show posULog p.val+3-2 = posULog p.val+1 by omega,pow_succ'] at hi
      exact save (o:=i/2) (j:=0) (i:=i%2) (Nat.div_lt_of_lt_mul hi)
        (by decide) (Nat.mod_lt i (by decide : 0 < 2)) _
    | k+3 => exact .done _

theorem owner {o : Nat} (ho : o < posU p.val) :
    Cover v u c d (ownerShape (posULog p.val)) 3 o := by
  have hp : 4 ≤ posULog p.val := by unfold posULog; omega
  let q := Tr.join 1 (mQuarterCap (posULog p.val)) (.tip (mNonce 4)) (.tip (mNonce 4))
  have quarter (i : Nat) (hi : i < 4 * posU p.val) : Cover v u c d q 1 i := by
    have hq : 2^(posULog p.val+3-1) = 4 * posU p.val := by
      rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm]; rfl
    have h := upper hc hd (k:=1) (i:=i) (by decide) (by omega) (by rwa [hq])
    exact ⟨h.1,h.2,bottom hc hd (by omega),bottom hc hd (by omega)⟩
  have half (i : Nat) (hi : i < 2 * posU p.val) :
      Cover v u c d (.join 1 (mHalfCap (posULog p.val)) q q) 2 i := by
    have hh : 2^(posULog p.val+3-2) = 2 * posU p.val := by
      rw [show posULog p.val+3-2 = posULog p.val+1 by omega,pow_succ']; rfl
    have h := upper hc hd (k:=2) (i:=i) (by decide) (by omega) (by rwa [hh])
    exact ⟨h.1,h.2,quarter _ (by omega),quarter _ (by omega)⟩
  have h := upper hc hd (k:=3) (i:=o) (by decide) (by omega) (by rw [Nat.add_sub_cancel];exact ho)
  exact ⟨h.1,h.2,half _ (by omega),half _ (by omega)⟩

theorem f_cover :
    ∀ k j i, k+j = posULog p.val → 0 < j → i < 2^j →
      Cover v u c d (shape 4 (posU p.val) k j i) (k+3) i
  | 0,j,i,e,_,hi => by
    rw [Nat.zero_add] at e
    subst j
    rw [shape,if_pos rfl]
    exact owner hc hd hi
  | k+1,j,i,e,hj,hi => by
    have hp : 2^(j+1) = 2*2^j := pow_succ' _ _
    rw [shape,if_neg (by simp)]
    have h := upper hc hd (k:=k+1+3) (i:=i) (by omega) (by omega)
      (by rw [show posULog p.val+3-(k+1+3) = j by omega];exact hi)
    refine ⟨h.1,h.2,?_,?_⟩
    · exact f_cover k (j+1) _ (by omega) (by omega) (by omega)
    · exact f_cover k (j+1) _ (by omega) (by omega) (by omega)

theorem f_top : CoverTop v u c d (ftsShape (posULog p.val)) (posULog p.val+3) := by
  have hp : 4 ≤ posULog p.val := by unfold posULog; omega
  obtain ⟨m,hm⟩ : ∃ m, posULog p.val = m+1 := ⟨posULog p.val-1,by omega⟩
  change CoverTop _ _ _ _ (shape 4 (posU p.val) (posULog p.val) 0 0) _
  rw [hm,shape,if_neg (by simp)]
  exact ⟨f_cover hc hd m 1 0 hm.symm (by decide) (by decide),
    f_cover hc hd m 1 1 hm.symm (by decide) (by decide)⟩

end

def LeavesAt (v u : CircuitVals) : STree → Prop
  | .ht l tr => ∀ lf n, v.av (.htLeaf l tr lf n) = u.av (.htLeaf l tr lf n)
  | .fts _ => True

theorem cover {t : STree} {c d : Ctx} (h : LeavesAt v u t)
    (hc : Below v t c) (hd : Below u t d) : CoverTop v u c d t.shape t.height := by
  cases t with
  | ht => exact ht_top h hc hd
  | fts => exact f_top hc hd

theorem below_up (v : CircuitVals) (w : WotsLeaf) : Below v w.sub (ctxU w (ctxOf v w.sub)) := by
  refine ⟨⟨fun k hk => ?_,rfl⟩,rfl⟩
  funext i n a b
  simp only [ctxU,upCtx,if_neg hk.ne]

theorem program_at {t : STree} (h : LeavesAt v u t) :
    Aligned v u (treeProg v t) (treeProg u t) := by
  rw [treeProg, treeProg]
  cases ht : t.up with
  | none => exact search (cover h ⟨⟨fun _ _ => rfl,rfl⟩,rfl⟩ ⟨⟨fun _ _ => rfl,rfl⟩,rfl⟩)
  | some f =>
    obtain rfl := up_some ht
    exact full _ (cover h (below_up v f) (below_up u f))
      fun a b => by rw [Unsent4.ask_root,Unsent4.ask_root]; exact .key (.same (stable_msg f a b))

theorem program (h : SameLeaves v u) (t : STree) :
    Aligned v u (treeProg v t) (treeProg u t) := by
  apply program_at
  cases t with
  | ht l tr => exact h l tr
  | fts => trivial

theorem tape_leaf {v : CircuitVals} (l : Fin 4) (tr : TreeN l.val)
    (lf : Fin (htN l.val)) (n : Fin (mNonce l.val)) (tape : List Query) :
    some (.htLeaf l tr lf n) ∈ tape.map (Leak.slot v) ↔
      canonicalQuery v (.htLeaf l tr lf n) ∈ tape := by
  constructor
  · intro hm
    obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
    rwa [Leak.slot_key he]
  · intro hm
    exact List.mem_map.mpr ⟨_,hm,slot_canonical ..⟩

theorem examined_seen {a b : Plant} {sd : List PairedVerify.Item} {sw : Words}
    (h : Seen sd sw a b) {s : Site} (ho : InOpen sd sw s) : Examined b s = Examined a s := by
  cases s <;> simp only [Examined]
  rename_i l tr lf n
  have hp : Pub sd sw (.ht l tr) := Classical.byContradiction fun hn =>
    PkE.unpublished_leaf hn lf n (.step _ ho)
  have he := (program_at (t := .ht l tr) (v := b.vals) (u := a.vals)
    (h.leaves l tr hp)).slots (stream (a.sr (.ht l tr))) .nil
  apply propext
  rw [h.sr l tr hp,← tape_leaf,← tape_leaf,treeRun,treeRun,he]

theorem replay (h : SameLeaves v u) (t : STree) (f : TimeN → Raw) :
    pairA v f t = pairA u f t ∧ Keys v u (callsOf v f t) (callsOf u f t) ∧
      (treeRun v f t).tape.length = (treeRun u f t).tape.length :=
  (program h t).run (stream f) .nil

end ShrincsGolfCandidate.S2769.Red.PkF

namespace ShrincsGolfCandidate.S2769.Red.PkF
open ShrincsGolf OracleComp PkH
open ShrincsGolfCandidate.S2769.Scheme

/-- All nodes in the selected tree are evaluated under the private
memo hash. The extra message address is above every selected node. -/
theorem pair_good (w : Plant) (t : STree) {p : VT × VT}
    (hp : pairA w.vals (w.sr t) t = some p) :
    PairGood (w.searchHash t) (ctxOf w.vals t) t.shape t.height p := by
  have he : evalWithAnswerFn (w.searchHash t) (treeProg w.vals t) = some p :=
    (Memo.realizes _ _ _).1.trans hp
  rw [treeProg] at he
  cases hu : t.up with
  | none =>
    rw [hu] at he
    cases t with
    | ht l tr => exact Signer.search2M_good _ _ _ _ _ he
    | fts p => rw [up_fts] at hu; cases hu
  | some f =>
    rw [hu] at he
    obtain rfl := up_some hu
    have hh : 0 < f.sub.height := by
      cases f.sub with
      | ht l => exact Nat.lt_trans Nat.one_pos (PkG.ht_sizes l).2.2.1
      | fts => exact Nat.zero_lt_succ _
    exact Signer.pair_congr _ (c := ctxU f (ctxOf w.vals f.sub)) (c' := ctxOf w.vals f.sub) rfl rfl hh (below_up w.vals f).ask
      (Signer.fullU_good _ _ _ _ _ _ he).1

/-- A predicate on shapes and addresses inherited by the children. -/
def All (P : Tr → Nat → Nat → Prop) : Tr → Nat → Nat → Prop
  | .tip n,k,i => P (.tip n) k i
  | .join b n l r,k,i =>
    P (.join b n l r) k i ∧ All P l (k-1) (2*i) ∧ All P r (k-1) (2*i+1)

theorem All.here {P : Tr → Nat → Nat → Prop} {tr k i} (h : All P tr k i) : P tr k i := by
  cases tr
  · exact h
  · exact h.1

theorem descend {P : Tr → Nat → Nat → Prop} {tr : Tr} {H : Nat} {h : Hash} {c : Ctx}
    {p : VT × VT} (hp : PairGood h c tr H p) (hP : All P tr H 0) :
    ∀ j k i x, k+j+1 = H → i < 2^(H-k) → subAt H p k i = some x →
      ∃ s, All P s k i ∧ x.Good h c s k i
  | 0,k,i,x,e,hi,hx => by
    rw [sub_top p (by omega)] at hx
    rw [show H-k = 1 by omega] at hi
    have ek : k = H-1 := by omega
    cases tr with
    | tip => exact hp.elim
    | join b n l r =>
      interval_cases i
      · obtain rfl : p.1 = x := Option.some.inj hx
        rw [ek]; exact ⟨l,hP.2.1,hp.2.1⟩
      · obtain rfl : p.2 = x := Option.some.inj hx
        rw [ek]; exact ⟨r,hP.2.2,hp.2.2⟩
  | j+1,k,i,x,e,hi,hx => by
    rw [sub_step p (by omega)] at hx
    obtain ⟨y,hy,hxy⟩ := Option.bind_eq_some_iff.mp hx
    have hu : i/2 < 2^(H-(k+1)) := by
      rw [show H-k = H-(k+1)+1 by omega,pow_succ] at hi; omega
    obtain ⟨s,hS,he⟩ := descend hp hP j (k+1) _ y (by omega) hu hy
    cases y with
    | low => cases hxy
    | up _ a b =>
      cases s with
      | tip => exact he.elim
      | join _ _ l r =>
        rw [kid,Nat.testBit_zero] at hxy
        split at hxy
        · rename_i h; rw [decide_eq_true_eq] at h
          obtain rfl := Option.some.inj hxy
          exact ⟨r,by simpa only [Nat.add_sub_cancel,show 2*(i/2)+1 = i by omega] using hS.2.2,
            by simpa only [Nat.add_sub_cancel,show 2*(i/2)+1 = i by omega] using he.2.2.2⟩
        · rename_i h; simp only [decide_eq_true_eq] at h
          obtain rfl := Option.some.inj hxy
          exact ⟨l,by simpa only [Nat.add_sub_cancel,show 2*(i/2) = i by omega] using hS.2.1,
            by simpa only [Nat.add_sub_cancel,show 2*(i/2) = i by omega] using he.2.2.1⟩

def FShape : Tr → Nat → Nat → Prop
  | .tip n,k,_ => n = mNonce 4 ∧ k = 0
  | .join ..,k,_ => 0 < k

theorem fshape (nd : Nat) : ∀ j d i, All FShape (shape 4 nd j d i) (j+3) i
  | 0,d,i => by
    rw [shape,if_pos rfl]
    simp [ownerShape,All,FShape]
  | j+1,d,i => by
    rw [shape,if_neg (by simp)]
    exact ⟨Nat.zero_lt_succ _,fshape nd j _ _,fshape nd j _ _⟩

theorem chosen_good (w : Plant) (t : STree) {P : Tr → Nat → Nat → Prop}
    (hP : All P t.shape t.height 0) (k i : Nat) (hk : k < t.height) (hi : i < 2^(t.height-k))
    {x : VT} (hx : w.selected t k i = some x) :
    ∃ tr, P tr k i ∧ x.Good (w.searchHash t) (ctxOf w.vals t) tr k i := by
  obtain ⟨p,hp,e⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨s,hS,he⟩ := descend (pair_good w t hp) hP (t.height-k-1) k i x (by omega) hi e
  exact ⟨s,hS.here,he⟩

theorem fts_selected (w : Plant) (p : PosN) (k i : Nat)
    (hk : k < posULog p.val+3) (hi : i < 2^(posULog p.val+3-k)) {x : VT}
    (hx : w.selected (.fts p) k i = some x) :
    ∃ tr, FShape tr k i ∧ x.Good (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) tr k i :=
  chosen_good w (.fts p) (fshape _ _ _ _) k i hk hi hx

theorem low (w : Plant) (p : PosN) (i : Nat) (hi : i < 8 * posU p.val)
    {x : VT} (hx : w.selected (.fts p) 0 i = some x) :
    ∃ v n m, x = .low v n m ∧ n < mNonce 4 := by
  have hh : i < 2^(posULog p.val+3-0) := by
    rw [Nat.sub_zero,pow_add,Nat.mul_comm]; exact hi
  obtain ⟨s,hS,hg⟩ := fts_selected w p 0 i (Nat.zero_lt_succ _) hh hx
  cases s with
  | join => exact (Nat.lt_irrefl _ hS).elim
  | tip =>
    cases x with
    | up => exact hg.elim
    | low => exact ⟨_,_,_,rfl,hg.1.trans_eq hS.1⟩

end ShrincsGolfCandidate.S2769.Red.PkF

namespace ShrincsGolfCandidate.S2769.Red.PkF
open ShrincsGolf OracleComp Memo
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

structure Shift (a b : Plant) : Prop where
  streams : b.sr = a.sr
  leaves : SameLeaves b.vals a.vals

namespace Shift
variable {a b : Plant} (h : Shift a b)
include h

theorem pair (t : STree) : pairA b.vals (b.sr t) t = pairA a.vals (a.sr t) t := by
  rw [h.streams]; exact (replay h.leaves t _).1

theorem root : rootPair b.vals b.sr = rootPair a.vals a.sr := by
  have e := h.pair topTree
  rw [pairA_none up_top,pairA_none up_top] at e
  rw [rootPair,rootPair,topPair,topPair,e]

theorem keys (t : STree) :
    Keys b.vals a.vals (callsOf b.vals (b.sr t) t) (callsOf a.vals (a.sr t) t) := by
  rw [h.streams]; exact (replay h.leaves t _).2.1

theorem readAt (t : STree) (q : Query)
    (test : ∀ s r, Move b.vals a.vals s r → (s = q ↔ r = q)) :
    b.readAt t q = a.readAt t q := by
  obtain ⟨he,hi⟩ := lookup (h.keys t) _ _ test
  simp only [Plant.readAt,he,hi]; rw [h.streams]

theorem hash (t : STree) {q r} (e : Read b.vals a.vals q r) :
    b.searchHash t q = a.searchHash t r := by
  rw [Plant.searchHash,Plant.searchHash,h.streams]
  exact (e.step (replay h.leaves t _).2.1 _).1

theorem eval (t : STree) {α : Type} {m m' : OracleComp HashSpec α}
    (e : Aligned b.vals a.vals m m') :
    evalWithAnswerFn (b.searchHash t) m = evalWithAnswerFn (a.searchHash t) m' := by
  induction e with
  | done => simp only [evalWithAnswerFn_pure]
  | ask e _ ih =>
    rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,evalWithAnswerFn_hQuery,
      h.hash t e]
    apply ih

theorem selected (t k i) : b.selected t k i = a.selected t k i := by
  simp only [Plant.selected,chosenA,h.pair]

theorem high (t k i) (hk : k ≠ 0) : b.input t k i = a.input t k i := by
  rw [Plant.input,Plant.input,h.selected,PkE.SameSearch.made_congr b.vals a.vals t k i]
  intro u e
  cases t <;> simp [STree.inputs,hk] at e

theorem nonce (p i) : (b.input (.fts p) 0 i).map Prod.fst =
    (a.input (.fts p) 0 i).map Prod.fst := by
  rw [Plant.input,Plant.input,h.selected]
  cases a.selected (.fts p) 0 i with
  | none => simp only [Option.bind_none]
  | some x =>
    cases x with
    | up => simp only [Option.bind_some,madeOf]
    | low => simp only [Option.bind_some,madeOf,Option.map_map,Function.comp_def]

theorem eighth (p i) (hi : i < 8 * posU p.val) :
    b.start (.fts p) 0 i = a.start (.fts p) 0 i := by
  rw [Plant.start,Plant.start,Plant.input,Plant.input,h.selected]
  cases he : a.selected (.fts p) 0 i with
  | none => simp only [Option.bind_none,Option.map_none]
  | some x =>
    obtain ⟨v,n,m,rfl,hn⟩ := low a p i hi he
    rw [Option.bind_some,Option.bind_some,SignU.low_inputs _ _ hi,SignU.low_inputs _ _ hi]
    simp only [Option.map_some]
    exact congrArg (fun z => some (chainNodeOf z)) (h.hash (.fts p) (.key (.tip ⟨p,i,n,hi,hn⟩)))

theorem upper_start (p : PosN) (k i : Nat) (hk : k ≠ 0)
    (hn : (STree.fts p).HasNode k i) :
    b.start (.fts p) k i = a.start (.fts p) k i := by
  rw [Plant.start,Plant.start,h.high _ _ _ hk,Plant.input]
  cases a.selected (.fts p) k i with
  | none => simp only [Option.bind_none,Option.map_none]
  | some x =>
    cases x with
    | low => simp [madeOf,STree.inputs,hk]
    | up _ l r _ =>
      let c : NodeCall := ⟨.fts p,k,i,0,l.val,r.val⟩
      have hc : c.Ok := ⟨hn,(STree.fts p).nCap_pos,fun _ => rfl⟩
      simp only [Option.bind_some,madeOf,Option.map_some]
      exact congrArg (fun z => some (chainNodeOf z))
        (h.hash (.fts p) (.key (.same (stable_node c hc hk))))

theorem quarter (p i) (hi : i < 4 * posU p.val) :
    b.start (.fts p) 1 i = a.start (.fts p) 1 i := by
  apply h.upper_start _ _ _ (by decide)
  refine ⟨by omega,?_⟩
  rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm]
  exact hi

theorem half (p i) (hi : i < 2 * posU p.val) :
    b.start (.fts p) 2 i = a.start (.fts p) 2 i := by
  apply h.upper_start _ _ _ (by decide)
  refine ⟨by omega,?_⟩
  rw [show posULog p.val+3-2 = posULog p.val+1 by omega,pow_succ']
  exact hi

theorem guard (p o d i st) (ho : o < posU p.val) (hd : d < 3)
    (hi : i < 2^(d+1)) (hs : st ≤ cap 0 d) :
    b.guardAt p o d i st = a.guardAt p o d i st := by
  have e : b.start (.fts p) (2-d) (2^(d+1)*o+i) = a.start (.fts p) (2-d) (2^(d+1)*o+i) := by
    interval_cases d
    · apply h.half; norm_num at hi ⊢; omega
    · apply h.quarter; norm_num at hi ⊢; omega
    · apply h.eighth; norm_num at hi ⊢; omega
  simp only [Plant.guardAt,e]
  exact congrArg (fun f => Option.map f _) (funext fun x =>
    h.eval (.fts p) (guards ho hd hi st 0 x (by omega)))


variable {sd : List PairedVerify.Item} {sw : Words}

omit h in
theorem tip_eq (hd : ∀ u, Disclosed sd sw u → labelNode b.vals u = labelNode a.vals u)
    (x : Tip) (ho : LowOpen sd sw (.fts x.p) 0 x.i) : x.node b.vals = x.node a.vals := by
  obtain ⟨hl,hr⟩ := ho (STree.eighth x.p x.i x.hi) (by rw [STree.inputs,dif_pos ⟨rfl,x.hi⟩])
  have e : (ownerTops b.vals x.p).getD x.i 0 = (ownerTops a.vals x.p).getD x.i 0 := by
    rw [ownerTops,ownerTops,List.getD_eq_getElem _ _ (by simpa using x.hi),
      List.getD_eq_getElem _ _ (by simpa using x.hi),List.getElem_map,List.getElem_map,
      List.getElem_finRange]
    exact Prod.ext (hd _ hl) (hd _ hr)
  rw [Tip.node,Tip.node,e]

theorem open_read (hd : ∀ u, Disclosed sd sw u → labelNode b.vals u = labelNode a.vals u)
    (c : NodeCall) (hc : c.Ok) (ho : LowOpen sd sw c.t c.k c.i) :
    b.readAt c.t c.q = a.readAt c.t c.q := by
  apply h.readAt
  intro s t e
  cases e with
  | same => exact Iff.rfl
  | tip x =>
    constructor
    · intro he
      obtain rfl := PkACD.nodeCall_inj (x.ok b.vals) hc he
      rw [tip_eq hd x ho]
    · intro he
      obtain rfl := PkACD.nodeCall_inj (x.ok a.vals) hc he
      rw [tip_eq hd x ho]

omit h in
theorem closed (w : Plant) (c : NodeCall) (hk : c.k = 0)
    (ho : ¬ (Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i)) :
    publicReads sd sw w (.inl c) = none := by
  classical
  have he : EarlyNode sd sw c w ↔ c.q ∈ callsOf w.vals (w.sr c.t) c.t := by
    cases c with
    | mk t k i n x y =>
      change k = 0 at hk; subst k
      cases t <;> simp only [EarlyNode,ho,not_false_eq_true,and_true]
  simp only [publicReads,he,Plant.readAt]
  split_ifs <;> simp_all only [not_true_eq_false, and_false]

theorem early (sd sw) (c : NodeCall) (hc : c.Ok) (hk : c.k ≠ 0) :
    EarlyNode sd sw c b ↔ EarlyNode sd sw c a := by
  have e := (lookup (h.keys c.t) _ _ (Move.same (stable_node c hc hk)).match_key).1
  unfold EarlyNode
  rw [e]
  cases c with
  | mk t k i n x y =>
    cases t <;> cases k with
    | zero => contradiction
    | succ k =>
      rcases k with _ | _ | _ | k <;> simp only [h.high _ 1 _ (by decide),h.high _ 2 _ (by decide),h.high _ 3 _ (by decide)]


theorem records (hd : ∀ u, Disclosed sd sw u → labelNode b.vals u = labelNode a.vals u) :
    publicReads sd sw b = publicReads sd sw a := by
  classical
  funext r
  cases r with
  | inl c =>
    by_cases hc : c.Ok
    · by_cases hk : c.k = 0
      · by_cases ho : Pub sd sw c.t ∧ LowOpen sd sw c.t c.k c.i
        · have e (w : Plant) : ¬ EarlyNode sd sw c w := by
            intro he
            have he' := he.2
            cases ht : c.t <;> simp only [ht,hk] at he' ho <;> exact he' ho
          simp only [publicReads,e,not_false_eq_true,and_true,h.open_read hd c hc ho.2]
        · rw [closed _ _ hk ho,closed _ _ hk ho]
      · simp only [publicReads]
        exact if_congr (and_congr Iff.rfl (not_congr (h.early sd sw c hc hk)))
          (h.readAt _ _ (Move.same (stable_node c hc hk)).match_key) rfl
    · simp [publicReads,hc]
  | inr g =>
    have e : g.hidden sd b = g.hidden sd a := by
      rw [GuardRead.hidden,GuardRead.hidden,h.guard _ _ _ _ _ g.owner.isLt g.d.isLt g.i.isLt g.st.isLt.le]
    simp only [publicReads]
    exact if_congr (Iff.of_eq e) rfl (h.readAt _ _ (Move.same (stable_guard g)).match_key)

theorem seen (hr : b.rt = a.rt)
    (hg : ∀ g, Disclosed sd sw (.inl (.inl g)) → b.gs g = a.gs g)
    (hf : ∀ c, Disclosed sd sw (.inl (.inr c)) → b.vals.st c = a.vals.st c)
    (hv : ∀ s, RawVisible sd sw s → b.av s = a.av s)
    (hm : ∀ s, s.shared = true → Disclosed sd sw (.inr s) →
      labelNode b.vals (.inr s) = labelNode a.vals (.inr s)) :
    Seen sd sw a b := by
  refine ⟨hg,hf,hv,hm,fun _ _ _ => congrFun h.streams _,fun l t _ => h.leaves l t,
    fun p _ => ⟨fun _ _ _ => congrArg _ (h.selected _ _ _),h.nonce p,
      fun o d i s ho hd hi hs _ => h.guard p o d i s ho hd hi hs⟩,
    hr,h.root,fun _ => congrArg _ (h.pair _),fun _ _ _ => h.pair _,
    fun f _ x y => h.readAt _ _ (Move.same (stable_msg f x y)).match_key,?_⟩
  intro ds ws hd hw
  apply h.records
  intro u hu
  have he := disclosed_mono hd hw hu
  rcases u with (g | c) | s
  · exact congrArg seedNode (hg g he)
  · exact hf c he
  · cases hp : s.shared with
    | true => exact hm s hp he
    | false =>
      rw [label_plain _ hp,label_plain _ hp]
      exact congrArg (siteRed s) (hv s ⟨he,by simp [Site.virtual,hp],.inl hp⟩)
end Shift
end ShrincsGolfCandidate.S2769.Red.PkF
