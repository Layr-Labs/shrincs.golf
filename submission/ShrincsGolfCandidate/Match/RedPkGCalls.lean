-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedBillDet2

/-! Address recovery for the detached game. Folded leaf queries belong
to the fixed circuit. The four bottom levels of F use local indices,
and only an eighth address carries a nonce. -/
namespace ShrincsGolfCandidate.S2769.Red
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Red (decodeBy_spec decodeBy_eq decodeBy_none)

namespace PkACD
theorem node_inside (c : NodeCall) : Unsent4.Inside c.t c.q := by
  obtain ⟨t,k,i,n,a,b⟩ := c
  cases t with
  | ht l tree => exact BudU.tq_ask l.isLt (tree_lt _ tree) [] k i n a b
  | fts p => exact BudU.fq_ask (p.isLt.trans (by decide)) [] [] k i n a b

theorem ht_ask {l : Fin 4} {tr : TreeN l.val} {k i : Nat}
    (h : (STree.ht l tr).HasNode k i) (n : Nat) (a b : Node) :
    (STree.ht l tr).ask k i n a b = wireHN l.val tr.val i (k-1) 0 a b := by
  obtain ⟨_,_,hi⟩ := h
  simp only [STree.ask,htCtx,if_neg (show ¬(k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i) by omega)]

def nodeKind (k : Nat) := if k < 4 then KIND_BGS_NODE else KIND_BGS_MERKLE
def nodeDepth (k : Nat) := if k < 4 then 3-k else k-4
def blockSize (k : Nat) := 2^(3-k)
def nodeOwner (k i : Nat) := if k < 4 then i / blockSize k else 0
def nodeIndex (k i : Nat) := if k < 4 then i % blockSize k else i

theorem fts_ask {p : PosN} {k i n : Nat} {a b : Node}
    (h : NodeCall.Ok ⟨.fts p,k,i,n,a,b⟩) :
    (STree.fts p).ask k i n a b = wireCircuit 1 (by decide) (nodeKind k) 0
      (bgsWord1 p.val 0 (nodeOwner k i)) (nodeIndex k i) (nodeDepth k) n [a,b] := by
  cases k with
  | zero => rfl
  | succ k =>
    have hn : n = 0 := h.2.2 (by simp [STree.inputs])
    subst n
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => simp [STree.ask,ftsCtx,wireRootN,nodeKind,nodeDepth,nodeOwner,nodeIndex,blockSize,Nat.mod_one]
    | k+3 =>
      simp only [nodeKind,nodeDepth,nodeOwner,nodeIndex,if_neg (show ¬k+3+1 < 4 by omega)]
      rfl

theorem f_bound {p : PosN} {k i : Nat} (h : (STree.fts p).HasNode k i) :
    nodeKind k < 16 ∧ nodeDepth k < 32 ∧ nodeOwner k i < 2^16 ∧ nodeIndex k i < 4096 := by
  obtain ⟨hk,hi⟩ := h
  have := posULog_le p.val
  have he : i < 4096 := pow_lt_4096 hi (by omega)
  unfold nodeKind nodeDepth nodeOwner nodeIndex
  split_ifs
  · exact ⟨by decide,by omega,lt_of_le_of_lt (Nat.div_le_self ..) (by omega),
      lt_of_le_of_lt (Nat.mod_le ..) he⟩
  · exact ⟨by decide,by omega,by decide,he⟩

theorem node_level {k l : Nat} (e1 : nodeKind k = nodeKind l)
    (e2 : nodeDepth k = nodeDepth l) : k = l := by
  unfold nodeKind at e1
  unfold nodeDepth at e2
  split_ifs at e1 e2 <;> first | omega | exact absurd e1 (by decide)

theorem node_index {k i j : Nat} (e1 : nodeOwner k i = nodeOwner k j)
    (e2 : nodeIndex k i = nodeIndex k j) : i = j := by
  unfold nodeOwner at e1
  unfold nodeIndex at e2
  split_ifs at e1 e2
  · rw [← Nat.mod_add_div i (blockSize k),← Nat.mod_add_div j (blockSize k),e1,e2]
  · exact e2

theorem fts_ask_inj {p : PosN} {k i n k' i' n' : Nat} {a b a' b' : Node}
    (h : NodeCall.Ok ⟨.fts p,k,i,n,a,b⟩) (h' : NodeCall.Ok ⟨.fts p,k',i',n',a',b'⟩)
    (e : (STree.fts p).ask k i n a b = (STree.fts p).ask k' i' n' a' b') :
    k = k' ∧ i = i' ∧ n = n' ∧ a = a' ∧ b = b' := by
  rw [fts_ask h,fts_ask h'] at e
  obtain ⟨hb,hd,ho,hi⟩ := f_bound (p:=p) (k:=k) (i:=i) h.1
  obtain ⟨hb',hd',ho',hi'⟩ := f_bound (p:=p) (k:=k') (i:=i') h'.1
  have hn : n < 3 := h.2.1
  have hn' : n' < 3 := h'.2.1
  obtain ⟨_,ek,_,eo,ei,ed,en,ex⟩ := wireCircuit_inj (b1:=1) (b2:=1) (ns1:=[a,b]) (ns2:=[a',b']) hb hb' (by decide) (by decide)
    (bgsWord1_lt ..) (bgsWord1_lt ..) hi hi' hd hd' (by omega) (by omega) rfl (by simp) (by simp) e
  obtain rfl := node_level ek ed
  exact ⟨rfl,node_index (w1_inj (p:=p) (q:=p) ho ho' eo).2 ei,en,by simpa using ex⟩

theorem ht_ask_inj {l : Fin 4} {tr : TreeN l.val} {k i n k' i' n' : Nat} {a b a' b' : Node}
    (h : NodeCall.Ok ⟨.ht l tr,k,i,n,a,b⟩) (h' : NodeCall.Ok ⟨.ht l tr,k',i',n',a',b'⟩)
    (e : (STree.ht l tr).ask k i n a b = (STree.ht l tr).ask k' i' n' a' b') :
    k = k' ∧ i = i' ∧ n = n' ∧ a = a' ∧ b = b' := by
  rw [ht_ask (k:=k) (i:=i) h.1,ht_ask (k:=k') (i:=i') h'.1] at e
  have hh : htHeight l.val ≤ 10 := (show ∀ l : Fin 4, htHeight l.val ≤ 10 by decide) l
  obtain ⟨hk,hi,hk0⟩ := h.1
  obtain ⟨hk',hi',hk0'⟩ := h'.1
  dsimp only at hk hk' hk0 hk0' hi hi'
  obtain ⟨_,_,_,_,ei,ek,_,ex⟩ := wireCircuit_inj (hb1 := by decide) (hb2 := by decide)
    (by decide) (by decide) (l.isLt.trans (by decide)) (l.isLt.trans (by decide)) (tree_lt l tr) (tree_lt l tr)
    (pow_lt_4096 hi (by omega)) (pow_lt_4096 hi' (by omega)) (by omega) (by omega)
    (by decide) (by decide) (by simp) (by simp) (by simp) e
  exact ⟨by omega,ei,(h.2.2 rfl).trans (h'.2.2 rfl).symm,by simpa using ex⟩

theorem nodeCall_inj {c d : NodeCall} (hc : c.Ok) (hd : d.Ok) (h : c.q = d.q) : c = d := by
  have ht := inside_inj (node_inside c) (h.symm ▸ node_inside d : Unsent4.Inside d.t c.q)
  obtain ⟨t,k,i,n,a,b⟩ := c
  obtain ⟨t',k',i',n',a',b'⟩ := d
  change t = t' at ht
  subst t'
  have e : k = k' ∧ i = i' ∧ n = n' ∧ a = a' ∧ b = b' := by
    cases t with
    | ht => exact ht_ask_inj hc hd h
    | fts => exact fts_ask_inj hc hd h
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
  rfl

theorem wotsQuery_inj {w w' : WotsLeaf} {c c' : Nat} {a b a' b' : Node} (hc : c < 2^24) (hc' : c' < 2^24)
    (h : wotsQuery w c a b = wotsQuery w' c' a' b') : w = w' ∧ c = c' ∧ a = a' ∧ b = b' := by
  have lf (x : WotsLeaf) : x.leaf.val < 4096 := x.leaf.isLt.trans_le ((htN_le _).trans (by decide))
  obtain ⟨hl,ht,hf,ec,ea,eb⟩ := wireHWots_inj (w.l.isLt.trans (by decide))
    (w'.l.isLt.trans (by decide)) (tree_lt _ w.tree) (tree_lt _ w'.tree) (lf w) (lf w') hc hc' h
  refine ⟨?_,ec,ea,eb⟩
  obtain ⟨l,t,f⟩ := w
  obtain ⟨l',t',f'⟩ := w'
  obtain rfl : l = l' := Fin.ext hl
  obtain rfl : t = t' := Fin.ext ht
  obtain rfl : f = f' := Fin.ext hf
  rfl
end PkACD

export PkACD (nodeCall_inj wotsQuery_inj)

namespace PkG
theorem nodeFrame_q {c : NodeCall} (h : c.Ok) : nodeFrame c.q = some c :=
  decodeBy_eq (fun _ _ ha hb e => nodeCall_inj ha hb e) h

theorem wotsFrame_wotsQuery (w : WotsLeaf) {c : Nat} (hc : c < 2 ^ 24) (lt rt : Node) :
    wotsFrame (wotsQuery w c lt rt) = some (w, c, lt, rt) :=
  decodeBy_eq (f := fun a : WotsLeaf × Nat × Node × Node => wotsQuery a.1 a.2.1 a.2.2.1 a.2.2.2) (a := (w, c, lt, rt))
    (fun _ _ ha hb e => Prod.ext_iff.2 ((wotsQuery_inj ha hb e).imp_right fun h => Prod.ext_iff.2 (h.imp_right Prod.ext_iff.2))) hc

open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_hQuery onlyQueries_pure onlyQueries_bind)
open ShrincsGolfCandidate.S2769.BudU (only_fill)

section
variable {P : Query → Prop} {c : Ctx}

def At (P : Query → Prop) (c : Ctx) (k i n : Nat) : Prop :=
  (∀ a b, P (c.ask k i n a b)) ∧ ∀ x, OnlyQueries P (c.finish k i x)

def Cover (P : Query → Prop) (c : Ctx) : Tr → Nat → Nat → Prop
  | .tip r, k, i => ∀ n < r, At P c k i n
  | .join _ _ l r, k, i => At P c k i 0 ∧ Cover P c l (k-1) (2*i) ∧ Cover P c r (k-1) (2*i+1)

def CoverTop (P : Query → Prop) (c : Ctx) : Tr → Nat → Prop
  | .tip _, _ => True
  | .join _ _ l r, k => Cover P c l (k-1) 0 ∧ Cover P c r (k-1) 1

theorem next_calls : ∀ t k i, Cover P c t k i → ∀ s, OnlyQueries P (nextM c t k i s) := by
  intro t
  induction t with
  | tip r =>
    intro k i hc s
    cases s with
    | tip seen =>
      rw [nextM]; split_ifs with h
      · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ((hc _ h).1 _ _)) fun a =>
          onlyQueries_bind ((hc _ h).2 a) fun _ => onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
    | join => exact onlyQueries_pure _ _
  | join b n tl tr il ir =>
    intro k i hc s
    cases s with
    | tip => exact onlyQueries_pure _ _
    | join seen l r xs ys q =>
      rw [nextM]; split_ifs
      · refine onlyQueries_bind (only_fill (il _ _ hc.2.1) (ir _ _ hc.2.2) _ _) fun y => ?_
        obtain ⟨ok,H⟩ := y
        dsimp only
        split
        · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc.1.1 _ _)) fun a =>
            onlyQueries_bind (hc.1.2 a) fun _ => onlyQueries_pure _ _
        · exact onlyQueries_pure _ _
      · exact onlyQueries_pure _ _

theorem add_calls {k i : Nat} (h : At P c k i 0) : ∀ ps m, OnlyQueries P (addM c k i ps m)
  | [], _ => onlyQueries_pure _ _
  | p :: ps, m => by
    rw [addM]; split_ifs
    · exact add_calls h ps m
    · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (h.1 _ _)) fun _ => add_calls h ps _

theorem for_calls {α β : Type} {f : α → OracleComp HashSpec β} :
    ∀ xs, (∀ a ∈ xs, OnlyQueries P (f a)) → OnlyQueries P (forL f xs)
  | [], _ => trivial
  | a :: xs, h => onlyQueries_bind (h a List.mem_cons_self) fun _ =>
    onlyQueries_bind (for_calls xs (fun x hx => h x (List.mem_cons_of_mem _ hx))) fun _ => onlyQueries_pure _ _

theorem batch_calls : ∀ t k i, Cover P c t k i → ∀ s, OnlyQueries P (batchM c t k i s)
  | .tip _, _, _, hc, .tip _ => by
    rw [batchM]
    refine onlyQueries_bind (for_calls _ fun n hn => ?_) fun _ => onlyQueries_pure _ _
    have ht := hc n (List.mem_range.mp (List.mem_of_mem_drop hn))
    exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (ht.1 _ _)) fun _ => onlyQueries_pure _ _
  | .join _ _ l r, _, _, hc, .join .. => by
    rw [batchM]
    exact onlyQueries_bind (batch_calls l _ _ hc.2.1 _) fun _ =>
      onlyQueries_bind (batch_calls r _ _ hc.2.2 _) fun _ =>
        onlyQueries_bind (add_calls hc.1 _ _) fun _ => onlyQueries_pure _ _
  | .tip _, _, _, _, .join .. => onlyQueries_pure _ _
  | .join .., _, _, _, .tip _ => onlyQueries_pure _ _

theorem search_calls {t : Tr} {k : Nat} (hc : CoverTop P c t k) : OnlyQueries P (searchM c t k) := by
  cases t with
  | tip => exact onlyQueries_pure _ _
  | join b n l r =>
    refine onlyQueries_bind (only_fill (next_calls l _ _ hc.1) (next_calls r _ _ hc.2) _ _) fun y => ?_
    obtain ⟨ok,H⟩ := y
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (batch_calls l _ _ hc.1 _) fun _ =>
        onlyQueries_bind (batch_calls r _ _ hc.2 _) fun _ => onlyQueries_pure _ _

theorem try_calls (A : Judge) (b : Nat) {l r : Tr} {k : Nat}
    (hl : Cover P c l (k-1) 0) (hr : Cover P c r (k-1) 1)
    (ht : ∀ a b, P (c.ask k 0 0 a b)) : ∀ n j H, OnlyQueries P (tryM c A restU b l r k n j H)
  | 0, _, _ => onlyQueries_pure _ _
  | n+1, j, H => by
    refine onlyQueries_bind (only_fill (next_calls _ _ _ hl) (next_calls _ _ _ hr) _ _) fun x => ?_
    split
    · exact onlyQueries_pure _ _
    · refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (ht _ _)) fun a => ?_
      split_ifs
      · exact onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
      · exact try_calls A b hl hr ht n _ _

theorem full_calls {t : Tr} {k : Nat} (A : Judge) (hc : CoverTop P c t k)
    (ht : ∀ a b, P (c.ask k 0 0 a b)) : OnlyQueries P (fullU c A t k) := by
  cases t with
  | tip => exact onlyQueries_pure _ _
  | join b n _ _ => exact try_calls A b hc.1 hc.2 ht n _ _

end

/-- No free choice of a nonce, index, or chain step at a physical read. -/
def Framed (v : CircuitVals) (t : STree) (q : Query) : Prop :=
  fixedLeaf v q ≠ none ∨
    (∃ c : NodeCall, c.Ok ∧ c.t = t ∧ c.q = q) ∨
    (∃ a : GuardRead, STree.fts a.pos = t ∧ a.q = q) ∨
    (∃ f x y, t.up = some f ∧ msgQ f x y = q)

structure Below (v : CircuitVals) (t : STree) (c : Ctx) : Prop where
  ask : ∀ k, k < t.height → c.ask k = (ctxOf v t).ask k
  finish : c.finish = (ctxOf v t).finish

variable {v : CircuitVals} {c : Ctx}

theorem ht_low {l : Fin 4} {tr : TreeN l.val} (hb : Below v (.ht l tr) c)
    {k i n : Nat} (hk : k < htHeight l.val) (hn : n < mNonce l.val)
    (ht : k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i) (hi : leafAtIdx l.val k i < htN l.val) :
    At (Framed v (.ht l tr)) c k i n := by
  constructor
  · intro a b
    rw [hb.ask _ hk]
    simp only [ctxOf,htCtx,if_pos ht]
    left
    exact ne_of_eq_of_ne (fixedLeaf_eq v l tr ⟨_,hi⟩ ⟨_,hn⟩) (by simp)
  · rw [hb.finish]; intro; exact onlyQueries_pure _ _

theorem ht_join {l : Fin 4} {tr : TreeN l.val} (hb : Below v (.ht l tr) c)
    {k i : Nat} (h : (STree.ht l tr).HasNode k i) :
    At (Framed v (.ht l tr)) c k i 0 := by
  constructor
  · intro a b
    rw [hb.ask _ h.1]
    refine .inr (.inl ⟨⟨.ht l tr,k,i,0,a,b⟩,⟨h,Nat.zero_lt_one,fun _ => rfl⟩,rfl,?_⟩)
    have hn : ¬ (k = 0 ∨ k = 1 ∧ htDeep l.val ≤ 2*i) := by obtain ⟨_,_,hi⟩ := h; omega
    simp only [NodeCall.q,STree.ask,ctxOf,htCtx,if_neg hn]
  · rw [hb.finish]; intro; exact onlyQueries_pure _ _

theorem ht_sizes : ∀ l : Fin 4, 2 ≤ htDeep l.val ∧ htDeep l.val ≤ htN l.val ∧
    1 < htHeight l.val ∧ htDeep l.val + (2 ^ (htHeight l.val - 1) - htDeep l.val / 2) = htN l.val ∧
    htDeep l.val % 2 = 0 := by decide

theorem ht_cover {l : Fin 4} {tr : TreeN l.val} (hb : Below v (.ht l tr) c) :
    ∀ k d i, k+d = htHeight l.val → 0 < d → i < 2^d → (k = 0 → i < htDeep l.val) →
      Cover (Framed v (.ht l tr)) c (shape l.val (htDeep l.val) k d i) k i
  | 0,d,i,e,hd,hi,hl => by
    have := (ht_sizes l).2.1
    rw [shape,if_neg (show l.val ≠ 4 from l.isLt.ne)]
    intro n hn
    exact ht_low hb (by omega) hn (.inl rfl) (by simp only [leafAtIdx,if_true]; exact (hl rfl).trans_le this)
  | k+1,d,i,e,hd,hi,_ => by
    obtain ⟨_,_,hh,hs,h2⟩ := ht_sizes l
    have hp : 2^(d+1) = 2*2^d := pow_succ' _ _
    rw [shape]
    split
    · rename_i h; obtain ⟨_,rfl,h⟩ := h
      rw [show d = htHeight l.val-1 by omega] at hi
      intro n hn
      apply ht_low hb (by omega) hn (.inr ⟨rfl,h⟩)
      simp only [leafAtIdx, Nat.one_ne_zero,if_false]; omega
    · rename_i h; have h' : k = 0 → 2*i < htDeep l.val := fun hk => Nat.lt_of_not_ge (fun ge => h ⟨l.isLt.ne,hk,ge⟩)
      refine ⟨ht_join hb ⟨by omega,by rw [show htHeight l.val - (k+1) = d by omega]; exact hi,by omega⟩,?_,?_⟩
      · exact ht_cover hb k (d+1) _ (by omega) (by omega) (by omega) (by intro hk; have := h' hk; omega)
      · exact ht_cover hb k (d+1) _ (by omega) (by omega) (by omega) (by intro hk; have := h' hk; omega)

theorem ht_top {l : Fin 4} {tr : TreeN l.val} (hb : Below v (.ht l tr) c) :
    CoverTop (Framed v (.ht l tr)) c (htShape l.val) (htHeight l.val) := by
  obtain ⟨ha,_,hh,_⟩ := ht_sizes l
  obtain ⟨m,hm⟩ : ∃ m, htHeight l.val = m+1 := ⟨htHeight l.val-1,by omega⟩
  rw [htShape,hm,shape,if_neg (by omega)]
  exact ⟨ht_cover hb m 1 0 (by omega) (by decide) (by decide) (by omega),
    ht_cover hb m 1 1 (by omega) (by decide) (by decide) (by omega)⟩

theorem guard_calls {p : PosN} {o d i : Nat} (ho : o < posU p.val) (hd : d < 3)
    (hi : i < 2^(d+1)) : ∀ n st x, st + n ≤ cap 0 d →
      OnlyQueries (Framed v (.fts p)) (ftsChainM p.val 0 o d i st n x)
  | 0, _, _, _ => onlyQueries_pure _ _
  | n+1, st, x, hn => by
    refine onlyQueries_bind ((onlyQueries_hQuery _ _).mpr ?_) fun _ =>
      guard_calls ho hd hi n (st+1) _ (by omega)
    exact .inr (.inr (.inl ⟨⟨p,⟨o,ho⟩,⟨d,hd⟩,⟨i,hi⟩,⟨st,by change st < cap 0 d; omega⟩,x⟩,rfl,rfl⟩))

theorem save_calls {p : PosN} {o d i : Nat} (ho : o < posU p.val) (hd : d < 3)
    (hi : i < 2^(d+1)) (x : Node) :
    OnlyQueries (Framed v (.fts p)) (ftsChainSaveM 16 p.val 0 o d i 0 x) :=
  onlyQueries_bind (guard_calls ho hd hi _ _ _ (by rw [show CodeW.capAt 16 o 0 d = cap 0 d from rfl]; omega)) fun _ =>
    onlyQueries_bind (guard_calls ho hd hi _ _ _ (by rw [show CodeW.capAt 16 o 0 d = cap 0 d from rfl]; omega)) fun _ => onlyQueries_pure _ _

theorem f_at {p : PosN} (hb : Below v (.fts p) c) {k i n : Nat}
    (hk : k < posULog p.val + 3) (hi : i < 2^(posULog p.val+3-k))
    (hn : n < mNonce 4) (hz : 0 < k → n = 0) : At (Framed v (.fts p)) c k i n := by
  constructor
  · intro a b
    rw [hb.ask _ hk]
    refine .inr (.inl ⟨⟨.fts p,k,i,n,a,b⟩,⟨⟨hk,hi⟩,hn,?_⟩,rfl,rfl⟩)
    intro he
    apply hz
    by_contra! h
    obtain rfl : k = 0 := by omega
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    change (STree.fts p).inputs 0 i = none at he
    rw [STree.inputs,dif_pos ⟨rfl,hi⟩] at he
    cases he
  · rw [hb.finish]
    intro x
    match k with
    | 0 =>
      rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
      exact save_calls (o:=i/8) (d:=2) (i:=i%8) (Nat.div_lt_of_lt_mul hi)
        (by decide) (Nat.mod_lt i (by decide : 0 < 8)) _
    | 1 =>
      rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm] at hi
      exact save_calls (o:=i/4) (d:=1) (i:=i%4) (Nat.div_lt_of_lt_mul hi)
        (by decide) (Nat.mod_lt i (by decide : 0 < 4)) _
    | 2 =>
      rw [show posULog p.val+3-2 = posULog p.val+1 by omega,pow_succ'] at hi
      exact save_calls (o:=i/2) (d:=0) (i:=i%2) (Nat.div_lt_of_lt_mul hi)
        (by decide) (Nat.mod_lt i (by decide : 0 < 2)) _
    | k+3 => exact onlyQueries_pure _ _

theorem owner_cover {p : PosN} (hb : Below v (.fts p) c) {o : Nat} (ho : o < posU p.val) :
    Cover (Framed v (.fts p)) c (ownerShape (posULog p.val)) 3 o := by
  have hp : 4 ≤ posULog p.val := by unfold posULog; omega
  have quarter (i : Nat) (hi : i < 4 * posU p.val) :
      Cover (Framed v (.fts p)) c (.join 1 (mQuarterCap (posULog p.val)) (.tip (mNonce 4)) (.tip (mNonce 4))) 1 i := by
    have hq : 2^(posULog p.val+3-1) = 4 * posU p.val := by
      rw [show posULog p.val+3-1 = posULog p.val+2 by omega,pow_add,Nat.mul_comm]; rfl
    have he : 2^(posULog p.val+3-0) = 8 * posU p.val := by rw [Nat.sub_zero,pow_add,Nat.mul_comm]; rfl
    refine ⟨f_at hb (by omega) (by rwa [hq]) (by decide) (fun _ => rfl),?_,?_⟩
    · intro n hn
      exact f_at hb (by omega) (by rw [he]; omega) hn (by omega)
    · intro n hn
      exact f_at hb (by omega) (by rw [he]; omega) hn (by omega)
  let q := Tr.join 1 (mQuarterCap (posULog p.val)) (.tip (mNonce 4)) (.tip (mNonce 4))
  have half (i : Nat) (hi : i < 2 * posU p.val) :
      Cover (Framed v (.fts p)) c (.join 1 (mHalfCap (posULog p.val)) q q) 2 i := by
    have hh : 2^(posULog p.val+3-2) = 2 * posU p.val := by
      rw [show posULog p.val+3-2 = posULog p.val+1 by omega,pow_succ']; rfl
    exact ⟨f_at hb (by omega) (by rwa [hh]) (by decide) (fun _ => rfl),
      quarter _ (by omega),quarter _ (by omega)⟩
  exact ⟨f_at hb (by omega) (by rw [Nat.add_sub_cancel];exact ho) (by decide) (fun _ => rfl),
    half _ (by omega),half _ (by omega)⟩

theorem f_cover {p : PosN} (hb : Below v (.fts p) c) :
    ∀ k d i, k+d = posULog p.val → 0 < d → i < 2^d →
      Cover (Framed v (.fts p)) c (shape 4 (posU p.val) k d i) (k+3) i
  | 0,d,i,e,_,hi => by
    rw [Nat.zero_add] at e
    subst d
    rw [shape,if_pos rfl]
    exact owner_cover hb hi
  | k+1,d,i,e,hd,hi => by
    have hp : 2^(d+1) = 2*2^d := pow_succ' _ _
    rw [shape,if_neg (by simp)]
    refine ⟨f_at hb (by omega) (by rw [show posULog p.val+3-(k+1+3) = d by omega];exact hi)
      (by decide) (fun _ => rfl),?_,?_⟩
    · exact f_cover hb k (d+1) _ (by omega) (by omega) (by omega)
    · exact f_cover hb k (d+1) _ (by omega) (by omega) (by omega)

theorem f_top {p : PosN} (hb : Below v (.fts p) c) :
    CoverTop (Framed v (.fts p)) c (ftsShape (posULog p.val)) (posULog p.val+3) := by
  have hp : 4 ≤ posULog p.val := by unfold posULog; omega
  obtain ⟨m,hm⟩ : ∃ m, posULog p.val = m+1 := ⟨posULog p.val-1,by omega⟩
  change CoverTop _ _ (shape 4 (posU p.val) (posULog p.val) 0 0) _
  rw [hm,shape,if_neg (by simp)]
  exact ⟨f_cover hb m 1 0 hm.symm (by decide) (by decide),
    f_cover hb m 1 1 hm.symm (by decide) (by decide)⟩

theorem tree_cover {t : STree} (hb : Below v t c) : CoverTop (Framed v t) c t.shape t.height := by
  cases t with
  | ht => exact ht_top hb
  | fts => exact f_top hb

theorem tree_calls (v : CircuitVals) (t : STree) : OnlyQueries (Framed v t) (treeProg v t) := by
  rw [treeProg]
  cases ht : t.up with
  | none => exact search_calls (tree_cover ⟨fun _ _ => rfl,rfl⟩)
  | some f =>
    obtain rfl := up_some ht
    have hb : Below v f.sub (ctxU f (ctxOf v f.sub)) := by
      refine ⟨fun k hk => ?_,rfl⟩
      funext i n a b
      simp only [ctxU,upCtx,if_neg hk.ne]
    exact full_calls _ (tree_cover hb) fun x y =>
      .inr (.inr (.inr ⟨f,x,y,ht,(Unsent4.ask_root ..).symm⟩))

/-- The fixed folded leaves do not consume stream indices. -/
theorem mem_calls {t : STree} {f : TimeN → BitVec 256} {q : Query}
    (h : q ∈ callsOf v f t) :
    (∃ c : NodeCall, c.Ok ∧ c.t = t ∧ c.q = q) ∨
    (∃ a : GuardRead, STree.fts a.pos = t ∧ a.q = q) ∨
    (∃ w x y, t.up = some w ∧ msgQ w x y = q) :=
  (Memo.domain (fixedLeaf v) (stream f) (tree_calls v t) [] (by simp) _ h).resolve_left
    (fun he => he (Memo.callsOf_fresh h))

end PkG
end ShrincsGolfCandidate.S2769.Red
