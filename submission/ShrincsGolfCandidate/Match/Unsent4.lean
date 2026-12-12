import ShrincsGolfCandidate.Match.RedPkB4
import ShrincsGolfCandidate.Match.RedPkC
import ShrincsGolfCandidate.Match.RedPlantUp
import ShrincsGolfCandidate.Match.RedPlantSite2

/-!
# Unsent counters: the root call of a search is the message hash (`Unsent4.lean`)
The tree `w.sub` below leaf `w` is searched by `searchU` of `Unsent3.lean`, in a context whose root call is the message hash of `w` with counter 0.
`restU` (`SkelSearch.lean`) is the second phase: it offers only pairs that the lazy phase has not tried (without this memory the search asks a call twice).
Planted answers: `stream f j` at a node call, and the same shifted by the carry of `w` (`shiftAns`) at a message call (`encU`).
* `chosen_aloneU`, `once_U`, `accepted_aloneU`: T7 and T4 when the choice depends on the message answers too; only the chosen pair has an accepted answer.
* `evalU`, `exists_plantedU`, `callsU_dep`: the real search on planted answers returns `pairU`, which depends on the stream only; such a hash exists; a place
  depends on earlier answers only.
-/

namespace ShrincsGolfCandidate.S2769.Red.Unsent4

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red ShrincsGolfCandidate.S2769.Red.PkB
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)

/-! ### Definitions -/

open Classical in
/-- What is planted at `q` for the stream answer `a`. -/
noncomputable def encU (sr : SrchTab) (w : WotsLeaf) (q : Query) : BitVec 256 ≃ BitVec 256 :=
  if ∃ a b, q = msgQ w a b then shiftAns w.l (auth0CarryOf sr w) else Equiv.refl _

/-! ### The result depends on the stream only -/

theorem sim_last (c c' : Ctx) (A : Judge) (k : Nat) : ∀ ps j, Sim (lastM c A k j ps) (lastM c' A k j ps)
  | [], _ => Sim.rfl' _
  | p :: ps, j => by
    unfold lastM
    refine (Sim.query _ _).bind fun a => ?_
    split_ifs
    exacts [Sim.rfl' _, Sim.rfl' _, sim_last c c' A k ps _]

theorem sim_rest (c c' : Ctx) (A : Judge) (b n : Nat) (tl tr : Tr) (k j : Nat) (h : Half) : Sim (restU c A b n tl tr k j h) (restU c' A b n tl tr k j h) := by
  unfold restU
  split_ifs
  exacts [(sim_batch c c' tl _ _ _ _ _).bind fun _ => (sim_batch c c' tr _ _ _ _ _).bind fun _ => sim_last c c' A k _ _, Sim.rfl' _]

theorem sim_try (c c' : Ctx) (A : Judge) {rest rest' : Nat → Half → OracleComp HashSpec (Option (VT × VT))} (hr : ∀ j h, Sim (rest j h) (rest' j h)) (b : Nat) (tl tr : Tr) (k : Nat) :
    ∀ n j H, Sim (tryM c A rest b tl tr k n j H) (tryM c' A rest' b tl tr k n j H)
  | 0, _, _ => Sim.rfl' _
  | n + 1, j, H => by
    unfold tryM
    refine (sim_fill (sim_next c c' tl _ _ _ _) (sim_next c c' tr _ _ _ _) _ _).bind fun x => ?_
    split
    · exact hr _ _
    · refine (Sim.query _ _).bind fun a => ?_
      split_ifs
      exacts [Sim.rfl' _, Sim.rfl' _, sim_try c c' A hr b tl tr k n _ _]

theorem sim_full (c c' : Ctx) (A : Judge) (t : Tr) (k : Nat) : Sim (fullU c A t k) (fullU c' A t k) := by
  cases t with
  | tip => exact Sim.rfl' _
  | join b n tl tr => exact sim_try c c' A (sim_rest c c' A b n tl tr k) b tl tr k n _ _

/-! ### Logs with whole answers -/

def lr (f : Nat → BitVec 256) : Nat → List Query → List (Query × BitVec 256)
  | _, [] => []
  | i, q :: l => (q, f i) :: lr f (i + 1) l
def nv (x : Query × BitVec 256) : Query × Node := (x.1, merkleNodeOf x.2)

section
variable {α β : Type} {f : Nat → BitVec 256}

theorem lr_append : ∀ i (l m : List Query), lr f i (l ++ m) = lr f i l ++ lr f (i + l.length) m
  | _, [], _ => by simp [lr]
  | i, q :: l, m => by simp only [List.cons_append, lr, lr_append (i + 1) l m, List.length_cons]; rw [show i + (l.length + 1) = i + 1 + l.length by omega]
theorem lr_nv : ∀ i (l : List Query), (lr f i l).map nv = lg f i l
  | _, [] => rfl
  | i, q :: l => by simp [lr, lg, nv, lr_nv (i + 1) l]
theorem lr_fst : ∀ i (l : List Query), (lr f i l).map Prod.fst = l
  | _, [] => rfl
  | i, q :: l => by simp [lr, lr_fst (i + 1) l]
theorem lr_get : ∀ i (l : List Query) (j : Nat), (lr f i l)[j]? = l[j]?.map fun q => (q, f (i + j))
  | _, [], _ => by simp [lr]
  | i, q :: l, 0 => by simp [lr]
  | i, q :: l, j + 1 => by simp only [lr, List.getElem?_cons_succ, lr_get (i + 1) l j]; rw [show i + 1 + j = i + (j + 1) by omega]

def SpA (p : OracleComp HashSpec α) (Q : α → List (Query × BitVec 256) → Prop) : Prop := ∀ f i, Q (runS f p i).1 (lr f i (runS f p i).2)
theorem SpA.pure {a : α} {Q : α → List (Query × BitVec 256) → Prop} (h : Q a []) : SpA (Pure.pure a) Q := fun _ _ => h
theorem SpA.query {q : Query} {Q : BitVec 256 → List (Query × BitVec 256) → Prop} (h : ∀ a, Q a [(q, a)]) : SpA (hQuery q) Q := fun f i => h (f i)
theorem SpA.bind {p : OracleComp HashSpec α} {g : α → OracleComp HashSpec β} {Q : α → List (Query × BitVec 256) → Prop} {Q' : β → List (Query × BitVec 256) → Prop}
    (h : SpA p Q) (hg : ∀ a L, Q a L → SpA (g a) fun b M => Q' b (L ++ M)) : SpA (p >>= g) Q' := fun f i => by
  rw [runS_bind, lr_append]; exact hg _ _ (h f i) f _
theorem SpA.of {p : OracleComp HashSpec α} {Q : α → List (Query × Node) → Prop} (h : Sp p Q) : SpA p fun a L => Q a (L.map nv) := fun f i => by
  beta_reduce; rw [lr_nv]; exact h f i
theorem Sp.and {p : OracleComp HashSpec α} {Q Q' : α → List (Query × Node) → Prop} (h : Sp p Q) (h' : Sp p Q') : Sp p fun a L => Q a L ∧ Q' a L :=
  fun f i => ⟨h f i, h' f i⟩
end

/-! ### What the search leaves -/

theorem any_sp {α : Type} (p : OracleComp HashSpec α) : Sp p fun _ _ => True := fun _ _ => trivial

/-- `fillM` forgets no entry. -/
theorem fill_grow {b : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)} :
    ∀ n h, Sp (fillM b nl nr n h) fun o _ => (∀ x ∈ h.xs, x ∈ o.2.xs) ∧ ∀ y ∈ h.ys, y ∈ o.2.ys
  | 0, h => Sp.pure ⟨fun _ => id, fun _ => id⟩
  | n + 1, h => by
    unfold fillM
    split_ifs
    · exact Sp.pure ⟨fun _ => id, fun _ => id⟩
    · refine (any_sp _).bind fun ⟨x, l'⟩ _ _ => ?_
      rcases x with _ | x
      · exact Sp.pure ⟨fun _ => id, fun _ => id⟩
      · exact (fill_grow n _).mono fun o _ g => ⟨fun z hz => g.1 z (List.mem_append_left _ hz), g.2⟩
    · refine (any_sp _).bind fun ⟨x, l'⟩ _ _ => ?_
      rcases x with _ | x
      · exact Sp.pure ⟨fun _ => id, fun _ => id⟩
      · exact (fill_grow n _).mono fun o _ g => ⟨g.1, fun z hz => g.2 z (List.mem_append_left _ hz)⟩

/-- A message call with its answer. -/
def mOut (c : Ctx) (k : Nat) (g : (Node × Node) × BitVec 256) : Query × BitVec 256 := (c.ask k 0 0 g.1.1 g.1.2, g.2)

/-- Records `l`, `r` of the node calls `N`; message calls `G`; result `o`. -/
structure UP (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) (o : Option (VT × VT)) (l r : St) (N : List (Query × BitVec 256))
    (G : List ((Node × Node) × BitVec 256)) : Prop where
  wl : W 3 tl l
  wr : W 3 tr r
  node : (outs c tl (k - 1) 0 l ++ outs c tr (k - 1) 1 r).Perm (N.map nv)
  once : (G.map Prod.fst).Nodup
  acc : ∀ g ∈ G, A g.2 = true → o.map key = some g.1
  ent : ∀ p, o = some p → EntA tl l p.1 ∧ EntA tr r p.2 ∧ agree b p.1.val p.2.val = true ∧ ∃ a, (key p, a) ∈ G ∧ A a = true

section
variable {c : Ctx} {A : Judge} {b : Nat} {tl tr : Tr} {k : Nat}

/-- The log `M` extends `N0`, `G0` to a finished search. -/
def Ext (c : Ctx) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) (N0 : List (Query × BitVec 256)) (G0 : List ((Node × Node) × BitVec 256)) (o : Option (VT × VT))
    (M : List (Query × BitVec 256)) : Prop :=
  ∃ l r N G, M.Perm (N ++ G.map (mOut c k)) ∧ UP c A b tl tr k o l r (N0 ++ N) (G0 ++ G)

theorem Ext.node {N0 N1 : List (Query × BitVec 256)} {G0 : List ((Node × Node) × BitVec 256)} {o : Option (VT × VT)} {M : List (Query × BitVec 256)}
    (h : Ext c A b tl tr k (N0 ++ N1) G0 o M) : Ext c A b tl tr k N0 G0 o (N1 ++ M) := by
  obtain ⟨l, r, N, G, h1, h2⟩ := h
  exact ⟨l, r, N1 ++ N, G, by rw [List.append_assoc]; exact h1.append_left _, by rw [← List.append_assoc]; exact h2⟩
theorem Ext.msg {N0 : List (Query × BitVec 256)} {G0 : List ((Node × Node) × BitVec 256)} {g : (Node × Node) × BitVec 256} {o : Option (VT × VT)} {M : List (Query × BitVec 256)}
    (h : Ext c A b tl tr k N0 (G0 ++ [g]) o M) : Ext c A b tl tr k N0 G0 o ([mOut c k g] ++ M) := by
  obtain ⟨l, r, N, G, h1, h2⟩ := h
  refine ⟨l, r, N, g :: G, ?_, by rw [List.append_assoc] at h2; exact h2⟩
  exact ((h1.cons _).trans List.perm_middle.symm)

theorem last_spec {l r : St} {N0 : List (Query × BitVec 256)} (wl : W 3 tl l) (wr : W 3 tr r) (hn : (outs c tl (k - 1) 0 l ++ outs c tr (k - 1) 1 r).Perm (N0.map nv)) :
    ∀ (ps : List (VT × VT)) (j : Nat) (G0 : List ((Node × Node) × BitVec 256)), (G0.map Prod.fst ++ ps.map key).Nodup → (∀ g ∈ G0, A g.2 = false) →
      (∀ p ∈ ps, EntA tl l p.1 ∧ EntA tr r p.2 ∧ agree b p.1.val p.2.val = true) → SpA (lastM c A k j ps) (Ext c A b tl tr k N0 G0)
  | [], _, G0, nd, rej, _ => SpA.pure ⟨l, r, [], [], by simp, wl, wr, by simpa using hn, by simpa using nd, fun g hg h => (by
      rw [List.append_nil] at hg; rw [rej g hg] at h; cases h), fun p e => (by cases e)⟩
  | p :: ps, j, G0, nd, rej, he => by
    unfold lastM
    have nd' : ((G0.map Prod.fst ++ [key p]) ++ ps.map key).Nodup := by simpa using nd
    refine (SpA.query (Q := fun a L => L = [mOut c k (key p, a)]) fun a => rfl).bind fun a L hL => ?_
    subst hL
    split_ifs with ha hs
    · refine SpA.pure (Ext.msg ⟨l, r, [], [], by simp, wl, wr, by simpa using hn, ?_, fun g hg h => ?_, fun p' e => ?_⟩)
      · simpa using (List.nodup_append.1 nd').1
      · rw [List.append_nil] at hg
        rcases List.mem_append.1 hg with hg | hg
        · rw [rej g hg] at h; cases h
        · rw [List.mem_singleton.1 hg]; rfl
      · obtain rfl := Option.some.inj e
        obtain ⟨e1, e2, e3⟩ := he p List.mem_cons_self
        exact ⟨e1, e2, e3, a, by simp, ha⟩
    · refine SpA.pure (Ext.msg ⟨l, r, [], [], by simp, wl, wr, by simpa using hn, ?_, fun g hg h => ?_, fun p' e => (by cases e)⟩)
      · simpa using (List.nodup_append.1 nd').1
      · rw [List.append_nil] at hg
        rcases List.mem_append.1 hg with hg | hg
        · rw [rej g hg] at h; cases h
        · rw [List.mem_singleton.1 hg] at h; exact absurd h ha
    · intro f i
      refine Ext.msg (last_spec wl wr hn ps _ (G0 ++ [(key p, a)]) (by simpa using nd') (fun g hg => ?_) (fun q hq => he q (List.mem_cons_of_mem _ hq)) f i)
      rcases List.mem_append.1 hg with hg | hg
      · exact rej g hg
      · rw [List.mem_singleton.1 hg]; simpa using ha

theorem rest_spec {n j : Nat} {H : Half} {N0 : List (Query × BitVec 256)} {G0 : List ((Node × Node) × BitVec 256)} (wl : W 1 tl H.l) (wr : W 1 tr H.r)
    (hn : (outs c tl (k - 1) 0 H.l ++ outs c tr (k - 1) 1 H.r).Perm (N0.map nv)) (nd : (G0.map Prod.fst).Nodup) (rej : ∀ g ∈ G0, A g.2 = false)
    (old : ∀ g ∈ G0, g.1.1 ∈ H.xs.map VT.val ∧ g.1.2 ∈ H.ys.map VT.val) : SpA (restU c A b n tl tr k j H) (Ext c A b tl tr k N0 G0) := by
  unfold restU
  split_ifs
  swap
  · exact SpA.pure ⟨H.l, H.r, [], [], by simp, wl.three, wr.three, by simpa using hn, by simpa using nd,
      fun g hg h => (by rw [List.append_nil] at hg; rw [rej g hg] at h; cases h), fun p e => (by cases e)⟩
  refine (SpA.of (batch_spec c tl _ _ _ wl)).bind fun L M1 ⟨l', pl⟩ => (SpA.of (batch_spec c tr _ _ _ wr)).bind fun R M2 ⟨r', pr⟩ => ?_
  have sub : ∀ p ∈ ((pairs b L.2 R.2).filter (newPair H)).take (n - (pairs b H.xs H.ys).length), p ∈ pairs b L.2 R.2 ∧ newPair H p = true := fun p hp => List.mem_filter.1 (List.mem_of_mem_take hp)
  have hp : (outs c tl (k - 1) 0 l' ++ outs c tr (k - 1) 1 r').Perm (((N0 ++ M1) ++ M2).map nv) := by
    have h1 := pl.perm; have h2 := pr.perm
    rw [← Multiset.coe_eq_coe] at h1 h2 hn ⊢
    simp only [List.map_append, ← Multiset.coe_add] at h1 h2 hn ⊢
    rw [h1, h2, ← hn]; abel
  intro f i
  refine Ext.node (Ext.node (last_spec pl.w pr.w hp _ _ G0 (List.nodup_append.2 ⟨nd, ?_, ?_⟩) rej (fun p h => ?_) f i))
  · exact (pairs_keys b pl.nd pr.nd).sublist (((List.take_sublist _ _).trans List.filter_sublist).map key)
  · rintro x hx _ hy rfl
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hy
    have o := old g hg
    have := (sub p hp).2
    rw [← e] at o
    simp only [newPair, key] at this o
    simp [o.1, o.2] at this
  · obtain ⟨m1, m2, m3⟩ := mem_pairs (sub p h).1
    exact ⟨pl.ent _ m1, pr.ent _ m2, m3⟩

theorem try_spec {m : Nat} : ∀ (n j : Nat) (H : Half) (N0 : List (Query × BitVec 256)) (G0 : List ((Node × Node) × BitVec 256)), Inv tl H.l → Inv tr H.r →
    HI b tl tr (G0.map Prod.fst) H → (outs c tl (k - 1) 0 H.l ++ outs c tr (k - 1) 1 H.r).Perm (N0.map nv) → (∀ g ∈ G0, A g.2 = false) →
      SpA (tryM c A (restU c A b m tl tr k) b tl tr k n j H) (Ext c A b tl tr k N0 G0)
  | 0, _, H, N0, G0, il, ir, hi, hn, rej => SpA.pure ⟨H.l, H.r, [], [], by simp, il.weak.three, ir.weak.three, by simpa using hn, by simpa using (List.nodup_append.1 hi.nk).1,
      fun g hg h => (by rw [List.append_nil] at hg; rw [rej g hg] at h; cases h), fun p e => (by cases e)⟩
  | n + 1, j, H, N0, G0, il, ir, hi, hn, rej => by
    unfold tryM
    refine (SpA.of (Sp.and (fill_spec c (next_spec c tl (k - 1) (2 * 0)) (next_spec c tr (k - 1) (2 * 0 + 1)) _ H il ir hi) (fill_grow _ H))).bind fun ⟨ok, h⟩ M ⟨F, g1, g2⟩ => ?_
    have hp : (outs c tl (k - 1) 0 h.l ++ outs c tr (k - 1) 1 h.r).Perm ((N0 ++ M).map nv) := by
      have h1 := F.perm
      rw [← Multiset.coe_eq_coe] at h1 hn ⊢
      simp only [List.map_append, ← Multiset.coe_add, Nat.mul_zero, Nat.zero_add] at h1 hn ⊢
      rw [h1, ← hn]; abel
    dsimp only
    split
    · intro f i
      refine Ext.node (rest_spec F.wl F.wr hp (List.nodup_append.1 hi.nk).1 rej (fun g hg => ?_) f i)
      obtain ⟨a1, a2⟩ := hi.mK g.1 (List.mem_map_of_mem hg)
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 a1
      obtain ⟨y, hy, ey⟩ := List.mem_map.1 a2
      exact ⟨List.mem_map.2 ⟨x, g1 x hx, ex⟩, List.mem_map.2 ⟨y, g2 y hy, ey⟩⟩
    · rename_i p q hq
      have hq : h.q = p :: q := hq
      have hok : ok = true := by
        by_contra hne
        have := F.no (by simpa using hne)
        rw [hq] at this; cases this
      obtain ⟨-, a2, a3, a4, -, -⟩ := F.yes hok
      obtain ⟨m1, m2, m3⟩ := a4.mq p (by rw [hq]; exact List.mem_cons_self)
      have nk := a4.nk
      rw [hq, List.map_cons, List.append_cons] at nk
      refine (SpA.query (Q := fun a L => L = [mOut c k (key p, a)]) fun a => rfl).bind fun a L hL => ?_
      subst hL
      split_ifs with ha hs
      · refine SpA.pure (Ext.node (Ext.msg ⟨h.l, h.r, [], [], by simp, F.wl.three, F.wr.three, by simpa using hp, ?_, fun g hg h => ?_, fun p' e => ?_⟩))
        · simpa using (List.nodup_append.1 nk).1
        · rw [List.append_nil] at hg
          rcases List.mem_append.1 hg with hg | hg
          · rw [rej g hg] at h; cases h
          · rw [List.mem_singleton.1 hg]; rfl
        · obtain rfl := Option.some.inj e
          exact ⟨(a4.ex _ m1).alone a2, (a4.ey _ m2).alone a3, m3, a, by simp, ha⟩
      · refine SpA.pure (Ext.node (Ext.msg ⟨h.l, h.r, [], [], by simp, F.wl.three, F.wr.three, by simpa using hp, ?_, fun g hg h => ?_, fun p' e => (by cases e)⟩))
        · simpa using (List.nodup_append.1 nk).1
        · rw [List.append_nil] at hg
          rcases List.mem_append.1 hg with hg | hg
          · rw [rej g hg] at h; cases h
          · rw [List.mem_singleton.1 hg] at h; exact absurd h ha
      · intro f i
        refine Ext.node (Ext.msg (try_spec n _ { h with q := q } (N0 ++ M) (G0 ++ [(key p, a)]) a2 a3 ⟨a4.ex, a4.ey, a4.nx, a4.ny, by simpa using nk, fun e he => ?_, fun x hx =>
          a4.mq x (by rw [hq]; exact List.mem_cons_of_mem _ hx)⟩ hp (fun g hg => ?_) f i))
        · rw [List.map_append] at he
          rcases List.mem_append.1 he with he | he
          · exact a4.mK e he
          · rw [List.mem_singleton.1 he]; exact ⟨List.mem_map_of_mem m1, List.mem_map_of_mem m2⟩
        · rcases List.mem_append.1 hg with hg | hg
          · exact rej g hg
          · rw [List.mem_singleton.1 hg]; simpa using ha
end

theorem full_spec (c : Ctx) (A : Judge) (b n : Nat) (tl tr : Tr) (k : Nat) : SpA (fullU c A (.join b n tl tr) k) (Ext c A b tl tr k [] []) :=
  try_spec n _ _ [] [] (Inv.init _) (Inv.init _) (by constructor <;> simp) (by simp [outs, recs_init]) (by simp)

/-! ### Places of the calls -/

theorem recs_lv {c c' : Ctx} (h : c.lv = c'.lv) : ∀ (tr : Tr) (k i : Nat) (s : St), recs c tr k i s = recs c' tr k i s
  | .tip _, k, i, .tip s => by simp only [recs, h]
  | .join _ _ tl tr, k, i, .join s l r _ _ _ => by simp only [recs, recs_lv h tl, recs_lv h tr]
  | .tip _, _, _, .join .. => rfl
  | .join .., _, _, .tip _ => rfl

theorem node_ne_msg (c : NodeCall) (w : WotsLeaf) (a b : Node) : c.q ≠ msgQ w a b := fun h => by
  have e := PkACD.queryTag_node c
  rw [h, msgQ, PkACD.queryTag_wotsQuery] at e
  exact absurd e (by decide)

theorem msgQ_inj {w w' : WotsLeaf} {a b a' b' : Node} (h : msgQ w a b = msgQ w' a' b') : w = w' ∧ a = a' ∧ b = b' := by
  obtain ⟨h1, -, h2, h3⟩ := PkACD.wotsQuery_inj (by decide) (by decide) h
  exact ⟨h1, h2, h3⟩

section
variable {ok : List Nat → Bool} {v : CircuitVals} {f : Nat → BitVec 256} {w : WotsLeaf}

theorem ask_root (c : Ctx) (n i : Nat) (a b : Node) : (ctxU w c).ask w.sub.height i n a b = msgQ w a b := if_pos rfl
theorem ask_node {k i n : Nat} (h : w.sub.HasNode k i) (a b : Node) : (ctxU w (ctxOf v w.sub)).ask k i n a b = (ctxOf v w.sub).ask k i n a b := by
  have := (hasNode_le h).1
  change (if k = w.sub.height then _ else _) = _
  rw [if_neg (by omega)]

theorem ask_rec {z : Rec} (o : (z.call v w.sub).Ok) (hzq : (z.call v w.sub).q = (ctxOf v w.sub).ask z.k z.i z.n z.a z.b) :
    (ctxU w (ctxOf v w.sub)).ask z.k z.i z.n z.a z.b = (z.call v w.sub).q := by
  have h1 : w.sub.HasNode z.k z.i := by
    have := o.1
    rw [Rec.call_t, (Rec.call_kin v w.sub z).1, (Rec.call_kin v w.sub z).2.1] at this
    exact this
  exact (ask_node h1 _ _).trans hzq.symm

/-- Everything about one search: node calls `N` with their records, message calls `G`. -/
theorem recsU (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) : ∃ b tl tr l r N G, Geo w.sub tl (w.sub.height - 1) 0 ∧ Geo w.sub tr (w.sub.height - 1) 1 ∧
    (lr f 0 (callsU ok v f w)).Perm (N ++ G.map (mOut (ctxU w (ctxOf v w.sub)) w.sub.height)) ∧
    UP (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) b tl tr w.sub.height (pairU ok f w) l r N G := by
  obtain ⟨b, n, tl, tr, hs, gl, gr⟩ := geo_top w.sub
  obtain ⟨l, r, N, G, h1, h2⟩ := full_spec (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) b n tl tr w.sub.height f 0
  have e : pairU ok f w = (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) (.join b n tl tr) w.sub.height) 0).1 := by
    unfold pairU; rw [hs]; exact (sim_full _ _ _ _ _ f 0).1
  rw [← e] at h2
  exact ⟨b, tl, tr, l, r, N, G, gl, gr, by unfold callsU; rw [hs]; exact h1, h2⟩

/-- The record of a node call. -/
theorem rec_of {b : Nat} {tl tr : Tr} {l r : St} {N : List (Query × BitVec 256)} {G : List ((Node × Node) × BitVec 256)} {A : Judge} {o : Option (VT × VT)}
    (gl : Geo w.sub tl (w.sub.height - 1) 0) (gr : Geo w.sub tr (w.sub.height - 1) 1) (u : UP (ctxU w (ctxOf v w.sub)) A b tl tr w.sub.height o l r N G) {x : Query × BitVec 256} (hx : x ∈ N) :
    ∃ z, (z ∈ recs (ctxOf v w.sub) tl (w.sub.height - 1) 0 l ∨ z ∈ recs (ctxOf v w.sub) tr (w.sub.height - 1) 1 r) ∧ (z.call v w.sub).Ok ∧ (z.call v w.sub).q = x.1 ∧ z.v = merkleNodeOf x.2 := by
  have hm := u.node.mem_iff.2 (List.mem_map_of_mem (f := nv) hx)
  simp only [outs, recs_lv (show (ctxU w (ctxOf v w.sub)).lv = (ctxOf v w.sub).lv from rfl)] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    obtain ⟨o1, o2, -⟩ := recs_ok v gl u.wl z hz
    obtain ⟨q1, q2⟩ := Prod.mk.inj e
    rw [ask_rec o1 o2] at q1
    exact ⟨z, .inl hz, o1, q1, q2⟩
  · obtain ⟨z, hz, e⟩ := List.mem_map.1 hm
    obtain ⟨o1, o2, -⟩ := recs_ok v gr u.wr z hz
    obtain ⟨q1, q2⟩ := Prod.mk.inj e
    rw [ask_rec o1 o2] at q1
    exact ⟨z, .inr hz, o1, q1, q2⟩

/-- Every call is a node call of the tree or the message hash above it. -/
theorem callsU_ok {q : Query} (h : q ∈ callsU ok v f w) : (∃ c : NodeCall, c.Ok ∧ c.t = w.sub ∧ c.q = q) ∨ ∃ a b, q = msgQ w a b := by
  obtain ⟨b, tl, tr, l, r, N, G, gl, gr, hp, u⟩ := recsU ok v f w
  rw [← lr_fst (f := f) 0 (callsU ok v f w)] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  rcases List.mem_append.1 (hp.mem_iff.1 hx) with hx | hx
  · obtain ⟨z, -, o, e, -⟩ := rec_of gl gr u hx
    exact .inl ⟨_, o, Rec.call_t v w.sub z, e⟩
  · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
    exact .inr ⟨_, _, ask_root _ _ _ _ _⟩

/-- Searches of different trees never share a call. -/
theorem callsU_tree {ok' : List Nat → Bool} {v' : CircuitVals} {f' : Nat → BitVec 256} {w' : WotsLeaf} {q : Query} (h : q ∈ callsU ok v f w) (h' : q ∈ callsU ok' v' f' w') : w.sub = w'.sub := by
  rcases callsU_ok h with ⟨c, hc, e, rfl⟩ | ⟨a, b, rfl⟩ <;> rcases callsU_ok h' with ⟨d, hd, e', q'⟩ | ⟨a', b', q'⟩
  · rw [← e, ← e', PkACD.nodeCall_inj hc hd q'.symm]
  · exact absurd q' (node_ne_msg _ _ _ _)
  · exact absurd q' (node_ne_msg _ _ _ _)
  · rw [(msgQ_inj q').1]

/-- T4 with message calls: **no input is hashed twice**. -/
theorem once_U (ok : List Nat → Bool) (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) : (callsU ok v f w).Nodup := by
  obtain ⟨b, tl, tr, l, r, N, G, gl, gr, hp, u⟩ := recsU ok v f w
  have hp := hp.map Prod.fst
  rw [lr_fst, List.map_append] at hp
  refine hp.nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩)
  · have hn := two_apart (i := 0) gl gr u.wl u.wr (recs_nodup v gl u.wl) (recs_nodup v gr u.wr)
    have hq := u.node.map Prod.fst
    simp only [outs, recs_lv (show (ctxU w (ctxOf v w.sub)).lv = (ctxOf v w.sub).lv from rfl)] at hq
    rw [← List.map_append, List.map_map, List.map_map] at hq
    refine hq.nodup_iff.1 (List.Nodup.map_on (fun x hx y hy h => ?_) (List.Nodup.of_map _ hn))
    have ok' : ∀ z ∈ recs (ctxOf v w.sub) tl (w.sub.height - 1) 0 l ++ recs (ctxOf v w.sub) tr (w.sub.height - 1) 1 r,
        (z.call v w.sub).Ok ∧ (z.call v w.sub).q = (ctxOf v w.sub).ask z.k z.i z.n z.a z.b ∧ (w.sub.isHtTip z.k z.i = true → z.a = 0 ∧ z.b = 0) := fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨o1, o2, o3, -⟩ := recs_ok v gl u.wl z hz; exact ⟨o1, o2, o3⟩
      · obtain ⟨o1, o2, o3, -⟩ := recs_ok v gr u.wr z hz; exact ⟨o1, o2, o3⟩
    obtain ⟨ox1, ox2, ox3⟩ := ok' x hx
    obtain ⟨oy1, oy2, oy3⟩ := ok' y hy
    change (ctxU w (ctxOf v w.sub)).ask _ _ _ _ _ = (ctxU w (ctxOf v w.sub)).ask _ _ _ _ _ at h
    rw [ask_rec ox1 ox2, ask_rec oy1 oy2] at h
    have htx := Rec.call_t v w.sub x; have hty := Rec.call_t v w.sub y
    have ⟨hxk, hxi, hxn⟩ := Rec.call_kin v w.sub x
    have ⟨hyk, hyi, hyn⟩ := Rec.call_kin v w.sub y
    rcases hx' : x.call v w.sub with ⟨tx, kx, ix, nx, ax, bx, cx⟩
    rcases hy' : y.call v w.sub with ⟨ty, ky, iy, ny, ay, by_, cy⟩
    rw [hx'] at ox1 h htx hxk hxi hxn
    rw [hy'] at oy1 h hty hyk hyi hyn
    dsimp only at htx hty hxk hxi hxn hyk hyi hyn
    subst htx; subst hty; subst hxk; subst hxi; subst hxn; subst hyk; subst hyi; subst hyn
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := ask_inj ox1 oy1 h
    have hab : x.a = y.a ∧ x.b = y.b := by
      cases htip : w.sub.isHtTip x.k x.i with
      | true =>
        obtain ⟨xa, xb⟩ := ox3 htip
        obtain ⟨ya, yb⟩ := oy3 (by rwa [← a1, ← a2])
        exact ⟨xa.trans ya.symm, xb.trans yb.symm⟩
      | false =>
        have ex : x.call v w.sub = ⟨w.sub, x.k, x.i, x.n, x.a, x.b, 0⟩ := by simp [Rec.call, htip]
        have ey : y.call v w.sub = ⟨w.sub, y.k, y.i, y.n, y.a, y.b, 0⟩ := by simp [Rec.call, ← a1, ← a2, htip]
        rw [hx'] at ex; rw [hy'] at ey
        obtain ⟨-, -, -, -, eax, ebx, -⟩ := NodeCall.mk.inj ex
        obtain ⟨-, -, -, -, eay, eby, -⟩ := NodeCall.mk.inj ey
        exact ⟨eax.symm.trans (a4.trans eay), ebx.symm.trans (a5.trans eby)⟩
    exact List.inj_on_of_nodup_map hn hx hy (by simp only [Rec.addr, a1, a2, a3, hab.1, hab.2])
  · have : (G.map (mOut (ctxU w (ctxOf v w.sub)) w.sub.height)).map Prod.fst = (G.map Prod.fst).map fun p => msgQ w p.1 p.2 := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun g _ => ask_root _ _ _ _ _
    rw [this]
    exact u.once.map fun p p' h => by obtain ⟨-, h1, h2⟩ := msgQ_inj h; exact Prod.ext h1 h2
  · rintro q hq _ hq' rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hq'
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, -, -, e', -⟩ := rec_of gl gr u hx
    exact node_ne_msg _ _ _ _ (e'.trans (e.symm.trans (ask_root _ _ _ _ _)))

/-- **Only the chosen pair has an accepted message answer.** -/
theorem accepted_aloneU {j : Nat} {a b : Node} (hc : (callsU ok v f w)[j]? = some (msgQ w a b)) (ha : accU ok w.l.val 0 (f j) = true) : (pairU ok f w).map key = some (a, b) := by
  obtain ⟨b', tl, tr, l, r, N, G, gl, gr, hp, u⟩ := recsU ok v f w
  have hm : (msgQ w a b, f j) ∈ lr f 0 (callsU ok v f w) := List.mem_of_getElem? (i := j) (by rw [lr_get, hc, Nat.zero_add]; rfl)
  rcases List.mem_append.1 (hp.mem_iff.1 hm) with hx | hx
  · obtain ⟨z, -, -, e, -⟩ := rec_of gl gr u hx
    exact absurd e (node_ne_msg _ _ _ _)
  · obtain ⟨g, hg, e⟩ := List.mem_map.1 hx
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [ask_root] at e1
    obtain ⟨-, h1, h2⟩ := msgQ_inj e1
    rw [u.acc g hg (by rw [e2]; exact ha)]
    exact congrArg some (Prod.ext h1 h2)
theorem chosen_accepted {p : VT × VT} (h : pairU ok f w = some p) : ∃ j : Nat, (callsU ok v f w)[j]? = some (msgQ w p.1.val p.2.val) ∧ accU ok w.l.val 0 (f j) = true := by
  obtain ⟨b', tl, tr, l, r, N, G, gl, gr, hp, u⟩ := recsU ok v f w
  obtain ⟨-, -, -, a, hg, ha⟩ := u.ent p h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (hp.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hg)))
  rw [lr_get] at hj
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hj
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have e1 := e1.trans (ask_root _ _ _ _ _)
  rw [Nat.zero_add] at e2
  exact ⟨j, by rw [hq, e1]; rfl, by rw [e2]; exact ha⟩

/-- T7 with message calls: **the chosen input is alone**, though the choice depends on the message answers. -/
theorem chosen_aloneU {c : NodeCall} (hk : c.Ok) (ht : c.t = w.sub) {j : Nat} {x : VT} (hx : chosenU ok f w c.k c.i = some x) (hc : (callsU ok v f w)[j]? = some c.q)
    (hv : merkleNodeOf (f j) = x.val) : madeOf v c.t c.k c.i x = some (c.n, c.a, c.b, c.c) := by
  obtain ⟨t, ck, ci, cn, ca, cb, cc⟩ := c
  dsimp only at ht hx ⊢
  subst ht
  obtain ⟨b, tl, tr, l, r, N, G, gl, gr, hp, u⟩ := recsU ok v f w
  obtain ⟨p, hp', hs⟩ := Option.bind_eq_some_iff.1 hx
  obtain ⟨e1, e2, -⟩ := u.ent p hp'
  obtain ⟨h1, h2, -⟩ := hasNode_le hk.1
  dsimp only at h1 h2
  obtain ⟨m, hm⟩ : ∃ m, w.sub.height - ck = m + 1 := ⟨w.sub.height - ck - 1, by omega⟩
  rw [hm] at h2
  unfold subAt at hs
  rw [hm, route_succ] at hs
  have hi : ci = idx (2 * 0 + (ci.testBit m).toNat) (route m ci) := by
    have := idx_route ci (m + 1) 0
    rw [route_succ, idx, Nat.mod_eq_of_lt h2] at this
    rw [this, Nat.zero_mul, Nat.zero_add]
  have hd : ci / 2 ^ m = 2 * 0 + (ci.testBit m).toNat := by
    have := idx_div (route m ci) (2 * 0 + (ci.testBit m).toNat); rwa [← hi, route_length] at this
  have hmem : (NodeCall.q ⟨w.sub, ck, ci, cn, ca, cb, cc⟩, f j) ∈ lr f 0 (callsU ok v f w) := List.mem_of_getElem? (i := j) (by rw [lr_get, hc, Nat.zero_add]; rfl)
  rcases List.mem_append.1 (hp.mem_iff.1 hmem) with hN | hG
  swap
  · obtain ⟨g, -, e⟩ := List.mem_map.1 hG
    exact absurd ((congrArg Prod.fst e).symm.trans (ask_root _ _ _ _ _)) (node_ne_msg _ _ _ _)
  obtain ⟨z, hz, oz, e, a6⟩ := rec_of gl gr u hN
  have htz := Rec.call_t v w.sub z
  have ⟨hzk, hzi, _⟩ := Rec.call_kin v w.sub z
  have heq : z.k = ck ∧ z.i = ci ∧ z.call v w.sub = ⟨w.sub, ck, ci, cn, ca, cb, cc⟩ := by
    rcases hz' : z.call v w.sub with ⟨tz, kz, iz, nz, az, bz, cz⟩
    rw [hz'] at oz e htz hzk hzi
    dsimp only at htz hzk hzi
    subst htz; subst hzk; subst hzi
    obtain ⟨a1, a2, a3, a4, a5, a6'⟩ := ask_inj oz hk e
    exact ⟨a1, a2, by simp only [a1, a2, a3, a4, a5, a6']⟩
  obtain ⟨a1, a2, hzc⟩ := heq
  have a6 : z.v = x.val := a6.trans hv
  rcases hz with hz | hz
  · obtain ⟨-, -, -, -, o3⟩ := recs_ok v gl u.wl z hz
    rw [a1, a2, show w.sub.height - 1 - ck = m by omega, hd] at o3
    have hb : ci.testBit m = false := by rcases h : ci.testBit m with _ | _ <;> [rfl; (rw [h] at o3; simp at o3)]
    rw [hb] at hs hi
    have := sub_alone v (route m ci) gl u.wl e1 hs z hz (by rw [route_length]; omega) (a2.trans hi) a6
    rwa [a1, a2, hzc] at this
  · obtain ⟨-, -, -, -, o3⟩ := recs_ok v gr u.wr z hz
    rw [a1, a2, show w.sub.height - 1 - ck = m by omega, hd] at o3
    have hb : ci.testBit m = true := by rcases h : ci.testBit m with _ | _ <;> [(rw [h] at o3; simp at o3); rfl]
    rw [hb] at hs hi
    have := sub_alone v (route m ci) gr u.wr e2 hs z hz (by rw [route_length]; omega) (a2.trans hi) a6
    rwa [a1, a2, hzc] at this

/-! ### Planting -/

theorem callsU_dep {g : Nat → BitVec 256} {n : Nat} (h : ∀ i < n, f i = g i) : (callsU ok v f w)[n]? = (callsU ok v g w)[n]? := runS_dep _ h

/-- The planted answers fit together. -/
theorem exists_plantedU (ok : List Nat → Bool) (v : CircuitVals) (sr : SrchTab) (f : Nat → BitVec 256) (w : WotsLeaf) :
    ∃ h : Hash, ∀ (j : Nat) (q : Query), (callsU ok v f w)[j]? = some q → h q = encU sr w q (f j) := by
  classical
  refine ⟨fun q => encU sr w q (f ((callsU ok v f w).idxOf q)), fun j q hj => ?_⟩
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  dsimp only
  rw [(once_U ok v f w).idxOf_getElem]

theorem eval_congr {α : Type} {P : Query → Prop} {h h' : Hash} (hh : ∀ q, P q → h q = h' q) {p : OracleComp HashSpec α} (hp : PkACD.Asks P p) : evalWithAnswerFn h p = evalWithAnswerFn h' p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    have e : ∀ g : Hash, evalWithAnswerFn g ((liftM (HashSpec.query q) : OracleComp HashSpec (BitVec 256)) >>= k) = evalWithAnswerFn g (k (g q)) := fun _ => rfl
    erw [e, e, hh q hp.1]; exact ih _ (hp.2 _)

theorem fits_geo {t : STree} : ∀ {tr : Tr} {k i : Nat}, Geo t tr k i → PkACD.Fits (PkACD.NodeOk t) tr k i
  | .tip r, k, i, g => fun n hn => by
    obtain ⟨u, hu, -⟩ := g.2.2
    exact ⟨g.1, lt_of_lt_of_le hn g.2.1, fun h => absurd (hu.symm.trans h) (by simp)⟩
  | .join _ _ _ _, _, _, ⟨g1, _, _, _, g4, g5⟩ => ⟨⟨g1, by decide, fun _ => rfl⟩, fits_geo g4, fits_geo g5⟩

section
variable {c : Ctx} {A A' : Judge} {h h' : Hash} {k : Nat} (hm : ∀ a b, A (h (c.ask k 0 0 a b)) = A' (h' (c.ask k 0 0 a b)))
  (hb : ∀ a b, A.bad (h (c.ask k 0 0 a b)) = A'.bad (h' (c.ask k 0 0 a b)))
include hm hb

theorem eval_last : ∀ ps j, evalWithAnswerFn h (lastM c A k j ps) = evalWithAnswerFn h' (lastM c A' k j ps)
  | [], _ => rfl
  | p :: ps, j => by
    unfold lastM
    rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_hQuery, hm, Judge.stop, Judge.stop, Judge.left, Judge.left, hb]
    by_cases q : A' (h' (c.ask k 0 0 p.1.val p.2.val)) = true
    · rw [if_pos q, if_pos q]; rfl
    · rw [if_neg q, if_neg q]
      split_ifs <;> first | exact eval_last ps _ | rfl

theorem eval_full {P : Nat → Nat → Nat → Prop} (hh : ∀ q, PkACD.At P c q → h q = h' q) {b n : Nat} {tl tr : Tr} (hl : PkACD.Fits P tl (k - 1) 0) (hr : PkACD.Fits P tr (k - 1) 1) :
    evalWithAnswerFn h (fullU c A (.join b n tl tr) k) = evalWithAnswerFn h' (fullU c A' (.join b n tl tr) k) := by
  have rest : ∀ j H, evalWithAnswerFn h (restU c A b n tl tr k j H) = evalWithAnswerFn h' (restU c A' b n tl tr k j H) := fun j H => by
    unfold restU
    split_ifs
    swap
    · rfl
    simp only [evalWithAnswerFn_bind]
    rw [eval_congr hh (PkACD.asks_batchM tl _ _ hl _), eval_congr hh (PkACD.asks_batchM tr _ _ hr _)]
    exact eval_last hm hb _ _
  have main : ∀ m j H, evalWithAnswerFn h (tryM c A (restU c A b n tl tr k) b tl tr k m j H) = evalWithAnswerFn h' (tryM c A' (restU c A' b n tl tr k) b tl tr k m j H) := fun m => by
    induction m with
    | zero => exact fun _ _ => rfl
    | succ m ih =>
      intro j H
      unfold tryM
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, eval_congr hh (PkACD.asks_fillM (PkACD.asks_nextM tl (k - 1) (2 * 0) hl) (PkACD.asks_nextM tr (k - 1) (2 * 0 + 1) hr) _ _)]
      generalize evalWithAnswerFn h' (fillM b _ _ _ H) = x
      obtain ⟨o, l, r, xs, ys, _ | ⟨p, q⟩⟩ := x
      · exact rest _ _
      · dsimp only
        rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_hQuery, hm, Judge.stop, Judge.stop, Judge.left, Judge.left, hb]
        by_cases q : A' (h' (c.ask k 0 0 p.1.val p.2.val)) = true
        · rw [if_pos q, if_pos q]; rfl
        · rw [if_neg q, if_neg q]
          split_ifs <;> first | exact ih _ _ | rfl
  exact main n _ _
end

theorem carry_lt (sr : SrchTab) (w : WotsLeaf) : auth0CarryOf sr w < htCarryT w.l.val := Nat.mod_lt _ (PkACD.nums w.l).2.1

theorem accU_shift (ok : List Nat → Bool) (sr : SrchTab) (w : WotsLeaf) (y : BitVec 256) :
    accU ok w.l.val (auth0CarryOf sr w) (shiftAns w.l (auth0CarryOf sr w) y) = accU ok w.l.val 0 y := by
  change Option.any _ _ = Option.any _ _; rw [decode_shiftAns w.l (carry_lt sr w)]
theorem accU_bad (ok : List Nat → Bool) (sr : SrchTab) (w : WotsLeaf) (y : BitVec 256) :
    (accU ok w.l.val (auth0CarryOf sr w)).bad (shiftAns w.l (auth0CarryOf sr w) y) = (accU ok w.l.val 0).bad y := by
  change Option.any _ _ = Option.any _ _; rw [decode_shiftAns w.l (carry_lt sr w)]

/-- **The real search on planted answers.** The signer compares with the carry of `w`, which depends on `sr`; the result depends on the stream only. -/
theorem evalU {sr : SrchTab} {h : Hash} (hh : ∀ (j : Nat) (q : Query), (callsU ok v f w)[j]? = some q → h q = encU sr w q (f j)) :
    evalWithAnswerFn h (realU ok v sr w) = pairU ok f w := by
  obtain ⟨b, n, tl, tr, hs, gl, gr⟩ := geo_top w.sub
  let h' : Hash := fun q => (encU sr w q).symm (h q)
  have e1 : evalWithAnswerFn h' (fullU (ctxU w (ctxOf v w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height) = pairU ok f w :=
    (eval_runS _ fun j q hj => by change (encU sr w q).symm (h q) = f j; rw [hh j q hj, Equiv.symm_apply_apply]).trans (sim_full _ _ _ _ _ f 0).1
  rw [← e1]
  unfold realU
  rw [hs]
  refine eval_full (P := PkACD.NodeOk w.sub) (fun x y => ?_) (fun x y => ?_) (fun q hq => ?_) (fits_geo gl) (fits_geo gr)
  · rw [ask_root]
    have e : encU sr w (msgQ w x y) = shiftAns w.l (auth0CarryOf sr w) := if_pos ⟨x, y, rfl⟩
    change _ = accU ok w.l.val 0 ((encU sr w (msgQ w x y)).symm (h (msgQ w x y)))
    rw [e, ← accU_shift ok sr w, Equiv.apply_symm_apply]
  · rw [ask_root]
    have e : encU sr w (msgQ w x y) = shiftAns w.l (auth0CarryOf sr w) := if_pos ⟨x, y, rfl⟩
    change _ = (accU ok w.l.val 0).bad ((encU sr w (msgQ w x y)).symm (h (msgQ w x y)))
    rw [e, ← accU_bad ok sr w, Equiv.apply_symm_apply]
  · obtain ⟨k, i, m, x, y, o, rfl⟩ := hq
    rw [ask_node o.1]
    have hne : ∀ x' y', (ctxOf v w.sub).ask k i m x y ≠ msgQ w x' y' := fun x' y' => by
      cases hw : w.sub with
      | ht l tree =>
        cases htip : isLeafTip l.val k i with
        | true =>
          let es := (tipsVals v l tree).getD (leafAtIdx l.val k i) []
          have eq : (ctxOf v (.ht l tree)).ask k i m x y = NodeCall.q ⟨.ht l tree, k, i, m, es.getD 0 0, es.getD 1 0, es.getD 2 0⟩ := by
            simp only [ctxOf, htCtx, NodeCall.q, htip, ↓reduceIte, Scheme.Fold.wireFoldLeafN,
              List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rfl
          rw [eq]; exact node_ne_msg _ w x' y'
        | false =>
          have eq : (ctxOf v (.ht l tree)).ask k i m x y = NodeCall.q ⟨.ht l tree, k, i, m, x, y, 0⟩ := by
            simp only [ctxOf, htCtx, NodeCall.q, htip, Bool.false_eq_true, ↓reduceIte]
          rw [eq]; exact node_ne_msg _ w x' y'
      | fts pos => exact node_ne_msg ⟨.fts pos, k, i, m, x, y, 0⟩ w x' y'
    have e : encU sr w ((ctxOf v w.sub).ask k i m x y) = Equiv.refl _ := if_neg fun ⟨x', y', e⟩ => hne x' y' e
    change _ = (encU sr w ((ctxOf v w.sub).ask k i m x y)).symm (h ((ctxOf v w.sub).ask k i m x y))
    rw [e]; rfl
end

end ShrincsGolfCandidate.S2769.Red.Unsent4
