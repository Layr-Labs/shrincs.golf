/-
EXT stream (extraction / classification). **Classification of winning transcripts** (`big/SECURITY.md`
section 4, assumption A0 of the design) for the abstract interface of `Scheme.lean`.

`classification`: if the verifier accepts `(m, σ)`, then, with respect to any set `returned` of honest
(message, signature) pairs,

  (B1)  some call of the verification is a second preimage (any class of rows 2-12 of the rate table), or
  (B2)  some chain-step call (OSTEP, FSTEP, FGSTEP) is on the honest value of a slot outside the forward
        closure of the returned signatures, or
  (B3)  some ODIG call is a layer-digest match, or
  (a)   the verifier's MDIG call is fresh and its answer is admissible and covered (`FreshCovered`), or
  (d)   `σ` agrees with a returned signature of `m` on everything the verifier reads (`SameView`): the
        replay that strong unforgeability excludes.

The proof is the walk of `big/SECURITY.md` section 4 from the public key downwards:
`layers_classify` (top layer first: Merkle binding, `OtsHash.walk_honest`, then the key signed or not, the
layer digest equal to the honest one or not), `forest_classify` (FROOT, Merkle binding, `ChildHash`
extraction with `ChildClosure.not_derivableFrom_gives_step`), and the comparison of digest inputs.

`classification_core` is the statement without any assumption on the returned signatures: without a
(B1), (B2), (B3) call the accepted signature is the HONEST view of its selection, the selection is covered
and every one-time key on its path signed before.

Per-class case split of the events this proof produces, against the rate table of `big/SECURITY.md` 3:
OSTEP / FSTEP / FGSTEP: second preimage or guess of one hidden 129-bit value; FGRP, OPK, FPK, ONODE,
FNODE, FROOT: second preimage only; ODIG: match; MDIG: fresh covered. No node class gets a guess term.

What remains to connect this to the certificate is listed at the end of the file.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme

namespace ShrincsGolfCandidate.BigRung.Sec.Extract

namespace Scheme

variable {Sh : Shape} {P : Cover.Params} {V N D Msg Rand DCtr LCtr Ans : Type}
variable (S : Scheme Sh P V N D Msg Rand DCtr LCtr Ans)
variable (returned : Set (Msg × Sig Sh P V N Rand DCtr LCtr))

/-! ### Events of lifted calls -/

theorem secondPreimage_ofChild (idx gc : ℕ) (c : ChildCall P V) :
    S.SecondPreimage (Call.ofChild idx gc c) ↔ (S.child idx gc).SecondPreimage (S.fseed idx gc) c := by
  cases c <;> rfl

theorem hiddenGuess_ofChild (idx gc : ℕ) (c : ChildCall P V) :
    S.HiddenGuess returned (Call.ofChild idx gc c) ↔
      (S.child idx gc).Guess (S.fseed idx gc) (S.fsigned returned idx gc) c := by
  cases c <;> rfl

theorem secondPreimage_ofOts (i q : ℕ) (c : OtsCall (Sh.l i) V) :
    S.SecondPreimage (Call.ofOts i q c) ↔ (S.ots i q).SecondPreimage (Sh.w i) (S.oseed i q) c := by
  cases c <;> rfl

theorem hiddenGuess_ofOts (i q : ℕ) (c : OtsCall (Sh.l i) V) :
    S.HiddenGuess returned (Call.ofOts i q c) ↔
      (S.ots i q).Guess (Sh.w i) (S.oseed i q) (S.osigned returned i q) c := by
  cases c <;> rfl

theorem secondPreimage_ofFNode (idx : ℕ) (c : NodeCall N) :
    S.SecondPreimage (Call.ofFNode idx c) ↔ c.SecondPreimage (S.fnode idx) (S.fpkH idx) := Iff.rfl

theorem secondPreimage_ofONode (i : ℕ) (c : NodeCall N) :
    S.SecondPreimage (Call.ofONode i c) ↔ c.SecondPreimage (S.onode i) (S.opkH i) := Iff.rfl

/-- A node call is never a guess: the node classes have no guess term. -/
theorem not_hiddenGuess_ofFNode (idx : ℕ) (c : NodeCall N) :
    ¬ S.HiddenGuess returned (Call.ofFNode idx c) := fun h => h

theorem not_hiddenGuess_ofONode (i : ℕ) (c : NodeCall N) :
    ¬ S.HiddenGuess returned (Call.ofONode i c) := fun h => h

/-! ### Membership in the trace -/

theorem mem_treeCalls {sel : Selection Sh P} {σ : Sig Sh P V N Rand DCtr LCtr} {t : Fin Sh.kt}
    {c : Call Sh P V N Msg Rand DCtr LCtr} :
    c ∈ S.treeCalls sel σ t ↔
      (∃ c' ∈ (S.child sel.idx (Sh.gc t (sel.child t))).calls (sel.word t) (σ.fsig t),
          Call.ofChild sel.idx (Sh.gc t (sel.child t)) c' = c) ∨
        ∃ c' ∈ climbCalls (S.fnode sel.idx) (σ.fpath t) 0 (Sh.gc t (sel.child t)) Sh.a
            (S.recChildPk sel σ t), Call.ofFNode sel.idx c' = c := by
  simp only [treeCalls, List.mem_append, List.mem_map]

theorem mem_forestCalls {sel : Selection Sh P} {σ : Sig Sh P V N Rand DCtr LCtr}
    {c : Call Sh P V N Msg Rand DCtr LCtr} :
    c ∈ S.forestCalls sel σ ↔ (∃ t, c ∈ S.treeCalls sel σ t) ∨ c = .froot sel.idx (S.recRoot sel σ) := by
  simp only [forestCalls, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_singleton]

theorem mem_layerCalls {idx : ℕ} {σ : Sig Sh P V N Rand DCtr LCtr} {i : ℕ} {x : Fin (Sh.l i) → ℕ}
    {c : Call Sh P V N Msg Rand DCtr LCtr} :
    c ∈ S.layerCalls idx σ i x ↔
      (∃ c' ∈ (S.ots i (Sh.key idx i)).calls (Sh.w i) x (σ.osig i), Call.ofOts i (Sh.key idx i) c' = c) ∨
        ∃ c' ∈ climbCalls (S.onode i) (σ.opath i) 0 (Sh.key idx i) (Sh.h i) (S.recOpk idx σ i x),
          Call.ofONode i c' = c := by
  simp only [layerCalls, List.mem_append, List.mem_map]

theorem layersCalls_succ {idx : ℕ} {σ : Sig Sh P V N Rand DCtr LCtr} {i r : ℕ} {M : N}
    {x : Fin (Sh.l i) → ℕ} (hdec : S.decode i (S.odig i (Sh.key idx i) (σ.lctr i) M) = some x) :
    S.layersCalls idx σ i (r + 1) M =
      .odig i (Sh.key idx i) (σ.lctr i) M ::
        (S.layerCalls idx σ i x ++ S.layersCalls idx σ (i + 1) r (S.layerRoot idx σ i x)) := by
  simp only [layersCalls, hdec]

theorem trace_of_select {m : Msg} {σ : Sig Sh P V N Rand DCtr LCtr} {sel : Selection Sh P}
    (hsel : S.select (S.mdig σ.dctr σ.R m) = some sel) :
    S.trace m σ = .mdig σ.dctr σ.R m ::
      (S.forestCalls sel σ ++ S.layersCalls sel.idx σ 0 Sh.d (S.recFKey sel σ)) := by
  simp only [trace, hsel]

/-- The verifier's MDIG call is the first call of every verification. -/
theorem mdig_mem_trace (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr) :
    Call.mdig σ.dctr σ.R m ∈ S.trace m σ := by
  unfold trace
  exact List.mem_cons_self

/-! ### One tree of the forest -/

/-- **Tree `t` of the forest** (`big/SECURITY.md` section 4 step 3). If the recomputed root of tree `t` is
the honest root, then some call of the tree is a second preimage, or some chain-step call is on a hidden
honest slot value, or the tree part of the signature is the honest one AND the codeword is derivable from
the codewords signed with the selected child. -/
theorem tree_classify (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (sel : Selection Sh P)
    (σ : Sig Sh P V N Rand DCtr LCtr) (t : Fin Sh.kt) (hchild : sel.child t < 2 ^ Sh.a)
    (hroot : S.recRoot sel σ t = S.frootsH sel.idx t) :
    (∃ c ∈ S.treeCalls sel σ t, S.SecondPreimage c) ∨
      (∃ c ∈ S.treeCalls sel σ t, S.HiddenGuess returned c) ∨
      (S.TreeHonest sel σ t ∧
        ChildClosure.DerivableFrom (S.fsigned returned sel.idx (Sh.gc t (sel.child t))) (sel.word t)) := by
  have hgc := Sh.gc_div t hchild
  have h' : climb (S.fnode sel.idx) (σ.fpath t) 0 (Sh.gc t (sel.child t)) Sh.a (S.recChildPk sel σ t) =
      merkleNode (S.fnode sel.idx) (S.fpkH sel.idx) (0 + Sh.a) (Sh.gc t (sel.child t) / 2 ^ Sh.a) := by
    rw [Nat.zero_add, hgc]
    exact hroot
  rcases climb_eq_node_cases _ _ _ _ _ _ _ h' with ⟨hx, hpath, -⟩ | ⟨c, hc, hsp⟩
  · have hacc : (S.child sel.idx (Sh.gc t (sel.child t))).recPk (sel.word t) (σ.fsig t) =
        (S.child sel.idx (Sh.gc t (sel.child t))).honestPk (S.fseed sel.idx (Sh.gc t (sel.child t))) := hx
    have hpath' : ∀ e, e < Sh.a →
        σ.fpath t e = S.fnodeH sel.idx e (sibling (Sh.gc t (sel.child t) / 2 ^ e)) := by
      intro e he
      have := hpath e he
      rw [Nat.zero_add] at this
      exact this
    by_cases hder : ChildClosure.DerivableFrom
        (S.fsigned returned sel.idx (Sh.gc t (sel.child t))) (sel.word t)
    · rcases (S.child sel.idx (Sh.gc t (sel.child t))).walk_honest _ (sel.word t) (σ.fsig t) hacc with
        ⟨c, hc, hsp⟩ | ⟨hsig, -⟩
      · exact Or.inl ⟨_, (S.mem_treeCalls).2 (Or.inl ⟨c, hc, rfl⟩), (S.secondPreimage_ofChild _ _ c).2 hsp⟩
      · exact Or.inr (Or.inr ⟨⟨hsig, hpath'⟩, hder⟩)
    · rcases (S.child sel.idx (Sh.gc t (sel.child t))).extraction _ hs hj hd _ (sel.word t) (σ.fsig t)
        hacc hder with ⟨c, hc, hsp⟩ | ⟨c, hc, hg⟩
      · exact Or.inl ⟨_, (S.mem_treeCalls).2 (Or.inl ⟨c, hc, rfl⟩), (S.secondPreimage_ofChild _ _ c).2 hsp⟩
      · exact Or.inr (Or.inl ⟨_, (S.mem_treeCalls).2 (Or.inl ⟨c, hc, rfl⟩),
          (S.hiddenGuess_ofChild returned _ _ c).2 hg⟩)
  · exact Or.inl ⟨_, (S.mem_treeCalls).2 (Or.inr ⟨c, hc, rfl⟩), hsp⟩

/-- **The forest.** If the recomputed few-time public key is the honest one, then some forest call is a
second preimage, or some chain-step call is on a hidden honest slot value, or every tree part is honest
and the selection is covered. -/
theorem forest_classify (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (sel : Selection Sh P)
    (σ : Sig Sh P V N Rand DCtr LCtr) (hchild : ∀ t, sel.child t < 2 ^ Sh.a)
    (hkey : S.recFKey sel σ = S.fkeyH sel.idx) :
    (∃ c ∈ S.forestCalls sel σ, S.SecondPreimage c) ∨
      (∃ c ∈ S.forestCalls sel σ, S.HiddenGuess returned c) ∨
      ((∀ t, S.TreeHonest sel σ t) ∧ S.Covered returned sel) := by
  classical
  by_cases hroots : S.recRoot sel σ = S.frootsH sel.idx
  · by_cases hev : ∃ t, (∃ c ∈ S.treeCalls sel σ t, S.SecondPreimage c) ∨
        ∃ c ∈ S.treeCalls sel σ t, S.HiddenGuess returned c
    · obtain ⟨t, ⟨c, hc, hsp⟩ | ⟨c, hc, hg⟩⟩ := hev
      · exact Or.inl ⟨c, (S.mem_forestCalls).2 (Or.inl ⟨t, hc⟩), hsp⟩
      · exact Or.inr (Or.inl ⟨c, (S.mem_forestCalls).2 (Or.inl ⟨t, hc⟩), hg⟩)
    · have hall : ∀ t, S.TreeHonest sel σ t ∧ ChildClosure.DerivableFrom
          (S.fsigned returned sel.idx (Sh.gc t (sel.child t))) (sel.word t) := by
        intro t
        rcases S.tree_classify returned hs hj hd sel σ t (hchild t) (congrFun hroots t) with h | h | h
        · exact absurd ⟨t, Or.inl h⟩ hev
        · exact absurd ⟨t, Or.inr h⟩ hev
        · exact h
      exact Or.inr (Or.inr ⟨fun t => (hall t).1, fun t => (hall t).2⟩)
  · exact Or.inl ⟨.froot sel.idx (S.recRoot sel σ), (S.mem_forestCalls).2 (Or.inr rfl), hroots, hkey⟩

/-! ### One layer of the hypertree -/

/-- **Layer `i`** (`big/SECURITY.md` section 4 step 2). The layer digest of `(σ.lctr i, M)` decodes to
`x`, and the root recomputed in layer `i` is the honest message of the key above. Then some call of the
layer is a second preimage, or some chain-step call is on a hidden honest slot value, or the layer digest
call is a layer-digest match, or `M` is the honest message of the key of layer `i`, the layer part of the
signature is the honest one, and that key signed before. -/
theorem layer_classify (wf : S.WellFormed) (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) (i : ℕ)
    (hi : i < Sh.d) (M : N) (x : Fin (Sh.l i) → ℕ)
    (hdec : S.decode i (S.odig i (Sh.key idx i) (σ.lctr i) M) = some x)
    (hroot : S.layerRoot idx σ i x = S.msgH (i + 1) (Sh.key idx (i + 1))) :
    (∃ c ∈ S.layerCalls idx σ i x, S.SecondPreimage c) ∨
      (∃ c ∈ S.layerCalls idx σ i x, S.HiddenGuess returned c) ∨
      S.LayerMatch (.odig i (Sh.key idx i) (σ.lctr i) M) ∨
      (M = S.msgH i (Sh.key idx i) ∧ S.LayerHonest idx σ i ∧ S.KeyUsed returned i (Sh.key idx i)) := by
  have h' : climb (S.onode i) (σ.opath i) 0 (Sh.key idx i) (Sh.h i) (S.recOpk idx σ i x) =
      merkleNode (S.onode i) (S.opkH i) (0 + Sh.h i) (Sh.key idx i / 2 ^ Sh.h i) := by
    rw [Nat.zero_add, ← Sh.key_succ]
    exact hroot
  rcases climb_eq_node_cases _ _ _ _ _ _ _ h' with ⟨hx, hpath, -⟩ | ⟨c, hc, hsp⟩
  · have hacc : (S.ots i (Sh.key idx i)).recPk (Sh.w i) x (σ.osig i) =
        (S.ots i (Sh.key idx i)).honestPk (Sh.w i) (S.oseed i (Sh.key idx i)) := hx
    have hpath' : ∀ e, e < Sh.h i → σ.opath i e = S.onodeH i e (sibling (Sh.key idx i / 2 ^ e)) := by
      intro e he
      have := hpath e he
      rw [Nat.zero_add] at this
      exact this
    have hxlt := wf.decode_lt i _ x hdec
    have hxsum := wf.decode_sum i _ x hdec
    have hpos : 0 < ∑ c, x c := by
      rw [hxsum]
      exact wf.vsum_pos i hi
    by_cases hder : OtsClosure.DerivableFrom (S.osigned returned i (Sh.key idx i)) x
    · -- derivable from what the key signed: the key signed, and the digits are its honest digits
      obtain ⟨c₀, -⟩ : ∃ c, 0 < x c := by
        by_contra hno
        have hzero : ∑ c, x c = 0 :=
          Finset.sum_eq_zero fun c _ => Nat.eq_zero_of_not_pos fun hp => hno ⟨c, hp⟩
        omega
      obtain ⟨y, ⟨hused, hy⟩, -⟩ := hder c₀
      have hxy : x = y := by
        by_contra hne
        obtain ⟨c, hc⟩ := equal_sum_antichain x y (by rw [hxsum, wf.decode_sum i _ y hy]) hne
        obtain ⟨y', ⟨-, hy'⟩, hle⟩ := hder c
        obtain rfl : y' = y := Option.some.inj (hy'.symm.trans hy)
        omega
      subst hxy
      rcases (S.ots i (Sh.key idx i)).walk_honest (Sh.w i) _ x (σ.osig i) hxlt hacc with
        ⟨c, hc, hsp⟩ | ⟨hsv, -⟩
      · exact Or.inl ⟨_, (S.mem_layerCalls).2 (Or.inl ⟨c, hc, rfl⟩), (S.secondPreimage_ofOts _ _ c).2 hsp⟩
      · by_cases heq : (σ.lctr i, M) = (S.octr i (Sh.key idx i), S.msgH i (Sh.key idx i))
        · have h1 : σ.lctr i = S.octr i (Sh.key idx i) := congrArg Prod.fst heq
          have h2 : M = S.msgH i (Sh.key idx i) := congrArg Prod.snd heq
          exact Or.inr (Or.inr (Or.inr ⟨h2, ⟨h1, x, hy, hsv, hpath'⟩, hused⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨heq, x, hdec, hy⟩))
    · rcases (S.ots i (Sh.key idx i)).extraction (Sh.w i) _ x (σ.osig i) hxlt hacc (Or.inr hpos) hder with
        ⟨c, hc, hsp⟩ | ⟨c, hc, hg⟩
      · exact Or.inl ⟨_, (S.mem_layerCalls).2 (Or.inl ⟨c, hc, rfl⟩), (S.secondPreimage_ofOts _ _ c).2 hsp⟩
      · exact Or.inr (Or.inl ⟨_, (S.mem_layerCalls).2 (Or.inl ⟨c, hc, rfl⟩),
          (S.hiddenGuess_ofOts returned _ _ c).2 hg⟩)
  · exact Or.inl ⟨_, (S.mem_layerCalls).2 (Or.inr ⟨c, hc, rfl⟩), hsp⟩

/-- **The hypertree, top layer first.** Layers `i, ..., i + r - 1` map `M` to the honest message of the
key of layer `i + r`. Then some call of these layers is a second preimage, a chain-step call on a hidden
honest slot value, or a layer-digest match; or `M` is the honest message of the key of layer `i`, every
one of these layer parts of the signature is the honest one, and every one of these keys signed before. -/
theorem layers_classify (wf : S.WellFormed) (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) :
    ∀ (r i : ℕ) (M : N), i + r ≤ Sh.d →
      S.layersFrom idx σ i r M = some (S.msgH (i + r) (Sh.key idx (i + r))) →
      (∃ c ∈ S.layersCalls idx σ i r M, S.SecondPreimage c) ∨
        (∃ c ∈ S.layersCalls idx σ i r M, S.HiddenGuess returned c) ∨
        (∃ c ∈ S.layersCalls idx σ i r M, S.LayerMatch c) ∨
        (M = S.msgH i (Sh.key idx i) ∧
          ∀ j, i ≤ j → j < i + r → S.LayerHonest idx σ j ∧ S.KeyUsed returned j (Sh.key idx j)) := by
  intro r
  induction r with
  | zero =>
    intro i M _ h
    exact Or.inr (Or.inr (Or.inr ⟨Option.some.inj h, fun j h1 h2 => absurd h2 (by omega)⟩))
  | succ r ih =>
    intro i M hir h
    simp only [layersFrom, Option.bind_eq_some_iff] at h
    obtain ⟨x, hdec, hrest⟩ := h
    have e : i + (r + 1) = i + 1 + r := by omega
    rw [e] at hrest
    have hcalls := S.layersCalls_succ (r := r) hdec
    rcases ih (i + 1) (S.layerRoot idx σ i x) (by omega) hrest with
      ⟨c, hc, hsp⟩ | ⟨c, hc, hg⟩ | ⟨c, hc, hm⟩ | ⟨hM', hupper⟩
    · exact Or.inl ⟨c, by rw [hcalls]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc), hsp⟩
    · exact Or.inr (Or.inl
        ⟨c, by rw [hcalls]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc), hg⟩)
    · exact Or.inr (Or.inr (Or.inl
        ⟨c, by rw [hcalls]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc), hm⟩))
    · rcases S.layer_classify returned wf idx σ i (by omega) M x hdec hM' with
        ⟨c, hc, hsp⟩ | ⟨c, hc, hg⟩ | hm | ⟨hM, hhon, hused⟩
      · exact Or.inl ⟨c, by rw [hcalls]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc), hsp⟩
      · exact Or.inr (Or.inl
          ⟨c, by rw [hcalls]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc), hg⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨_, by rw [hcalls]; exact List.mem_cons_self, hm⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨hM, fun j hij hjr => ?_⟩))
        by_cases hji : j = i
        · subst hji
          exact ⟨hhon, hused⟩
        · exact hupper j (by omega) (by omega)

/-! ### The whole verification -/

/-- **Classification, core form** (no assumption on the returned signatures). If the verifier accepts
`(m, σ)`, then some call of the verification is a second preimage (B1), or some chain-step call is on a
hidden honest slot value (B2), or some ODIG call is a layer-digest match (B3), or: the digest is
admissible, everything the verifier reads in `σ` besides `R` and the digest counter is the honest value
for the selection of the digest, the selection is covered by the returned signatures, and every one-time
key on its path signed before. -/
theorem classification_core (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (wf : S.WellFormed)
    (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr) (hacc : S.Accepts m σ) :
    (∃ c ∈ S.trace m σ, S.SecondPreimage c) ∨
      (∃ c ∈ S.trace m σ, S.HiddenGuess returned c) ∨
      (∃ c ∈ S.trace m σ, S.LayerMatch c) ∨
      ∃ sel, S.select (S.mdig σ.dctr σ.R m) = some sel ∧ S.HonestView sel σ ∧ S.Covered returned sel ∧
        ∀ i, i < Sh.d → S.KeyUsed returned i (Sh.key sel.idx i) := by
  obtain ⟨sel, hsel, hlayers⟩ := hacc
  have htrace := S.trace_of_select hsel
  have hidx := wf.select_idx_lt _ sel hsel
  have hkeyd : Sh.key sel.idx (0 + Sh.d) = 0 := by
    rw [Nat.zero_add]
    exact Nat.div_eq_of_lt hidx
  have hl : S.layersFrom sel.idx σ 0 Sh.d (S.recFKey sel σ) =
      some (S.msgH (0 + Sh.d) (Sh.key sel.idx (0 + Sh.d))) := by
    rw [hkeyd, Nat.zero_add]
    exact hlayers
  rcases S.layers_classify returned wf sel.idx σ Sh.d 0 _ (by omega) hl with
    ⟨c, hc, hsp⟩ | ⟨c, hc, hg⟩ | ⟨c, hc, hm⟩ | ⟨hM, hlay⟩
  · exact Or.inl ⟨c, by rw [htrace]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc), hsp⟩
  · exact Or.inr (Or.inl
      ⟨c, by rw [htrace]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc), hg⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨c, by rw [htrace]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hc), hm⟩))
  · have hkey : S.recFKey sel σ = S.fkeyH sel.idx := by
      rw [hM, Sh.key_zero]
      rfl
    rcases S.forest_classify returned hs hj hd sel σ (wf.select_child_lt _ sel hsel) hkey with
      ⟨c, hc, hsp⟩ | ⟨c, hc, hg⟩ | ⟨htrees, hcov⟩
    · exact Or.inl ⟨c, by rw [htrace]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc), hsp⟩
    · exact Or.inr (Or.inl
        ⟨c, by rw [htrace]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hc), hg⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨sel, hsel,
        ⟨htrees, fun i hi => (hlay i (Nat.zero_le _) (by omega)).1⟩, hcov,
        fun i hi => (hlay i (Nat.zero_le _) (by omega)).2⟩))

/-! ### Coverage of a selection -/

/-- The codewords signed with child `c` of tree `t` of instance `idx`, by tree and child index (the form
of `Mix.signedWith` and of the skeleton's `sameChild`): the global child index determines the tree. -/
theorem fsigned_gc (wf : S.WellFormed) (idx : ℕ) (t : Fin Sh.kt) (c : ℕ) (hc : c < 2 ^ Sh.a) :
    S.fsigned returned idx (Sh.gc t c) =
      {u | ∃ p ∈ returned, ∃ sel, S.selOf p = some sel ∧ sel.idx = idx ∧ sel.child t = c ∧
        sel.word t = u} := by
  ext u
  constructor
  · rintro ⟨p, hp, sel, hsel, hidx, t', hgc, hw⟩
    have hc' := wf.select_child_lt _ sel hsel t'
    have h1 := Sh.gc_div t' hc'
    rw [hgc, Sh.gc_div t hc] at h1
    obtain rfl : t = t' := Fin.ext h1
    have h2 : sel.child t = c := by
      unfold Shape.gc at hgc
      omega
    exact ⟨p, hp, sel, hsel, hidx, h2, hw⟩
  · rintro ⟨p, hp, sel, hsel, hidx, hch, hw⟩
    exact ⟨p, hp, sel, hsel, hidx, t, by rw [hch], hw⟩

/-- **A covered selection has a returned signature in its instance** (`covered_nonempty` of
`big/HOPS.md` H8): nothing is derivable from nothing, so with at least one tree and one group, coverage
by the returned signatures needs a returned signature that selected the same instance (and, in every
tree, the same child). In particular the accepted digest of a request that failed later in a layer search
is not covered on its own account. -/
theorem covered_nonempty (hkt : 0 < Sh.kt) (hk : 0 < P.k) {sel : Selection Sh P}
    (h : S.Covered returned sel) :
    ∃ p ∈ returned, ∃ sel', S.selOf p = some sel' ∧ sel'.idx = sel.idx := by
  obtain ⟨u, p, hp, sel', hsel', hidx, -⟩ := (h ⟨0, hkt⟩).nonempty hk
  exact ⟨p, hp, sel', hsel', hidx⟩

/-- Coverage is monotone in the set of returned signatures. -/
theorem Covered.mono {returned returned' : Set (Msg × Sig Sh P V N Rand DCtr LCtr)}
    (hsub : returned ⊆ returned') {sel : Selection Sh P} (h : S.Covered returned sel) :
    S.Covered returned' sel := fun t =>
  (h t).mono (by
    rintro u ⟨p, hp, rest⟩
    exact ⟨p, hsub hp, rest⟩)

/-- Two honest views of the same selection with the same randomizer and digest counter agree on
everything the verifier reads. -/
theorem sameView_of_honestView (sel : Selection Sh P) (σ σ' : Sig Sh P V N Rand DCtr LCtr)
    (hR : σ.R = σ'.R) (hctr : σ.dctr = σ'.dctr) (h : S.HonestView sel σ) (h' : S.HonestView sel σ') :
    Sig.SameView sel σ σ' := by
  refine ⟨hR, hctr, fun t => ⟨fun g a hg i => ?_, fun g b hg => ?_, fun e he => ?_⟩, fun i hi => ?_⟩
  · rw [(h.1 t).1.1 g a hg i, (h'.1 t).1.1 g a hg i]
  · rw [(h.1 t).1.2 g b hg, (h'.1 t).1.2 g b hg]
  · rw [(h.1 t).2 e he, (h'.1 t).2 e he]
  · obtain ⟨hc, x, hx, hsv, hpath⟩ := h.2 i hi
    obtain ⟨hc', x', hx', hsv', hpath'⟩ := h'.2 i hi
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    refine ⟨hc.trans hc'.symm, fun c => ?_, fun e he => ?_⟩
    · rw [hsv c, hsv' c]
    · rw [hpath e he, hpath' e he]

/-- **Classification of an accepting verification** (`big/SECURITY.md` section 4). `returned` is any set
of honest (message, signature) pairs. If the verifier accepts `(m, σ)`, then one of:
(B1) a second-preimage call; (B2) a chain-step call on a hidden honest slot value; (B3) a layer-digest
match; (a) the verifier's digest input is not the digest input of a returned signature and its digest is
admissible and covered by the returned signatures; (d) `σ` agrees with a returned signature of the same
message on everything the verifier reads. -/
theorem classification (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (wf : S.WellFormed)
    (hret : ∀ p ∈ returned, S.IsHonest p.1 p.2) (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr)
    (hacc : S.Accepts m σ) :
    (∃ c ∈ S.trace m σ, S.SecondPreimage c) ∨
      (∃ c ∈ S.trace m σ, S.HiddenGuess returned c) ∨
      (∃ c ∈ S.trace m σ, S.LayerMatch c) ∨
      (∃ sel, S.select (S.mdig σ.dctr σ.R m) = some sel ∧
        (∀ p ∈ returned, (p.2.dctr, p.2.R, p.1) ≠ (σ.dctr, σ.R, m)) ∧ S.Covered returned sel) ∨
      ∃ p ∈ returned, p.1 = m ∧
        ∃ sel, S.select (S.mdig σ.dctr σ.R m) = some sel ∧ Sig.SameView sel σ p.2 := by
  classical
  rcases S.classification_core returned hs hj hd wf m σ hacc with h | h | h | ⟨sel, hsel, hview, hcov, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · by_cases hfresh : ∀ p ∈ returned, (p.2.dctr, p.2.R, p.1) ≠ (σ.dctr, σ.R, m)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨sel, hsel, hfresh, hcov⟩)))
    · rw [not_forall] at hfresh
      obtain ⟨p, hp⟩ := hfresh
      rw [Classical.not_imp, not_not] at hp
      obtain ⟨hp, heq⟩ := hp
      have h1 : p.2.dctr = σ.dctr := congrArg Prod.fst heq
      have h2 : p.2.R = σ.R := congrArg (fun z => z.2.1) heq
      have h3 : p.1 = m := congrArg (fun z => z.2.2) heq
      obtain ⟨sel', hsel', hview'⟩ := hret p hp
      rw [h1, h2, h3, hsel] at hsel'
      obtain rfl : sel = sel' := Option.some.inj hsel'
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, h3, sel, hsel,
        S.sameView_of_honestView sel σ p.2 h2.symm h1.symm hview hview'⟩)))

/-- **The same, with every non-replay case as an event of a call of the verification**: an accepting
verification contains a call that is (B1), (B2), (B3) or a fresh covered digest (the verifier's MDIG
call), unless the pair is a replay. -/
theorem classification_events (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (wf : S.WellFormed)
    (hret : ∀ p ∈ returned, S.IsHonest p.1 p.2) (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr)
    (hacc : S.Accepts m σ) :
    (∃ c ∈ S.trace m σ, S.SecondPreimage c ∨ S.HiddenGuess returned c ∨ S.LayerMatch c ∨
        S.FreshCovered returned c) ∨
      ∃ p ∈ returned, p.1 = m ∧
        ∃ sel, S.select (S.mdig σ.dctr σ.R m) = some sel ∧ Sig.SameView sel σ p.2 := by
  rcases S.classification returned hs hj hd wf hret m σ hacc with
    ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨sel, hsel, hfresh, hcov⟩ | h
  · exact Or.inl ⟨c, hc, Or.inl h⟩
  · exact Or.inl ⟨c, hc, Or.inr (Or.inl h)⟩
  · exact Or.inl ⟨c, hc, Or.inr (Or.inr (Or.inl h))⟩
  · exact Or.inl ⟨_, S.mdig_mem_trace m σ, Or.inr (Or.inr (Or.inr ⟨hfresh, sel, hsel, hcov⟩))⟩
  · exact Or.inr h

/-- **`winning_classification`** in the form of `big/PROOF-PLAN.md` 4.7: an accepted pair that is not a
replay of a returned pair, in a verification without (B1), (B2), (B3) call, has an admissible digest
covered by the returned signatures, and its digest input is not the digest input of a returned
signature. -/
theorem winning_classification (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (wf : S.WellFormed)
    (hret : ∀ p ∈ returned, S.IsHonest p.1 p.2) (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr)
    (hacc : S.Accepts m σ)
    (hfresh : ∀ p ∈ returned, p.1 = m →
      ∀ sel, S.select (S.mdig σ.dctr σ.R m) = some sel → ¬ Sig.SameView sel σ p.2)
    (hno : ∀ c ∈ S.trace m σ,
      ¬ S.SecondPreimage c ∧ ¬ S.HiddenGuess returned c ∧ ¬ S.LayerMatch c) :
    ∃ sel, S.select (S.mdig σ.dctr σ.R m) = some sel ∧ S.Covered returned sel ∧
      ∀ p ∈ returned, (p.2.dctr, p.2.R, p.1) ≠ (σ.dctr, σ.R, m) := by
  rcases S.classification returned hs hj hd wf hret m σ hacc with
    ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨sel, hsel, hfr, hcov⟩ | ⟨p, hp, hpm, sel, hsel, hsame⟩
  · exact absurd h (hno c hc).1
  · exact absurd h (hno c hc).2.1
  · exact absurd h (hno c hc).2.2
  · exact ⟨sel, hsel, hcov, hfr⟩
  · exact absurd hsame (hfresh p hp hpm sel hsel)

/-- **The first event of the verification.** Unless the pair is a replay, the trace of an accepting
verification splits at a first call that is an event; no earlier call of the verification is one. -/
theorem first_event (hs : 0 < P.s) (hj : P.j < P.k) (hd : 0 < P.dg) (wf : S.WellFormed)
    (hret : ∀ p ∈ returned, S.IsHonest p.1 p.2) (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr)
    (hacc : S.Accepts m σ)
    (hfresh : ∀ p ∈ returned, p.1 = m →
      ∀ sel, S.select (S.mdig σ.dctr σ.R m) = some sel → ¬ Sig.SameView sel σ p.2) :
    ∃ pre c post, S.trace m σ = pre ++ c :: post ∧
      (S.SecondPreimage c ∨ S.HiddenGuess returned c ∨ S.LayerMatch c ∨ S.FreshCovered returned c) ∧
      ∀ e ∈ pre, ¬ (S.SecondPreimage e ∨ S.HiddenGuess returned e ∨ S.LayerMatch e ∨
        S.FreshCovered returned e) := by
  apply exists_first_of_exists_mem
  rcases S.classification_events returned hs hj hd wf hret m σ hacc with h | ⟨p, hp, hpm, sel, hsel, hsame⟩
  · exact h
  · exact absurd hsame (hfresh p hp hpm sel hsel)

end Scheme

/-! ### What remains between this file and `winning_classification` on the functional programs

Target (`big/HOPS.md` H8, the statement GAME consumes): for one hash function `H`, a secret key `sk`, a
list `hist` of pairs returned by `Spec.sign` under `H`, and `(msg, sig) ∉ hist` accepted by `Spec.verify`
under `H` with the honest public key: if no input of `Spec.qtrace H (Spec.verify ..)` is a
`SecondPreimage`, a `HiddenGuess` or a `LayerMatch`, then the verifier's digest is `Covered` by the
digests of `hist` and its MDIG input is not the accepted input of an entry of `hist`.

It follows from `Scheme.winning_classification` and `Scheme.trace_inRange` for the instance `S` of
`Scheme` built from `(G, H, sk)`:
`ostep i q c p v = T129 (H (stepQuery (wordAH 2 i 0 q) c p v))`, `opk i q e = T128 (H (packQuery (wordAH 3
i 0 q) (List.ofFn e)))`, `onode i e g l r = T128 (H (nodeQuery (onodeWord i e g) l r))`,
`odig i q ctr M = H (layerInput i q M ctr)`, the four child classes with the words `wordAF 7 / 8 / 9 / 10`,
`fnode` with `fnodeWord`, `froot` with `wordAF 12 0 0 idx`, `mdig ctr R m = H (digestInput R m ctr)`,
`decode i = decodeDigits (G.layer i)`, `select = G.parseDigest` with the unranked codewords,
`oseed` / `fseed` = `T129` of the OSEED / FSEED answers, `octr i q` = the accepted counter of the layer
search of key `(i, q)`; and the view `p ↦ Sig` of `Spec.SigParts` (child values consumed in slot order
according to the codeword). Obligations, each with the definitions it waits for:

* (V1) verify bridge, SPEC-B `Spec.verify` (exists): `Spec.eval H (Spec.verify G msg pk sig) = true` iff
  `decodeSig G sig = some p` and the abstract verifier of `S` maps the view of `p` to `pk`;
  `Spec.qtrace H (Spec.verify G msg pk sig)` is the framed `S.trace`. Proved so far: the two primitives
  (`SpecBridge.eval_walk`, `qtrace_walk`, `eval_climb`, `qtrace_climb`) and the hypertree half
  (`SpecInstance.lean`: the instance `schemeOf`, `frame`, `viewOf`; `eval_verifyLayers`,
  `qtrace_verifyLayers`). Left: `groupsFromSig` / `childFromSig` / `verifyTree` (needs V2 for the
  child-signature view) and the top level of `Spec.verify`.
* (V2) codewords, SPEC-A `Spec.ChildCodec` against SPEC-B's provisional `Gen.unrankCodeword`: for
  `rho < |C|` the list `G.unrankCodeword rho` is the list form of a `Cover.Codeword G.child` (the two
  streams have not yet identified their unranking functions).
* (V3) `Scheme.WellFormed`, SPEC-A `Spec.LayerCodec`, `Spec.Digest`: accepted digits are below the
  radices and sum to `V_i`, `V_i > 0`, `idx < 2^H`, child index below `2^a`; and injectivity of the
  decoding on accepted pinned words, to restate `LayerMatch` with the 128 pinned bits.
* (H1) honest structure, SPEC-B `Spec.Structure` (exists; honest values are evaluations of the signer's
  tree programs): `Spec.opk`, `Spec.onode`, `Spec.fpk`, `Spec.fewTimePk`, `Spec.layerMessage` and the
  key-generation output equal `S.opkH`, `S.onodeH`, `S.fpkH`, `S.fkeyH`, `S.msgH`, `S.pk` (the level
  lists of `Spec.tree` against `merkleNode`).
* (S1) signer, SPEC-B `Spec.sign` (exists): a returned signature decodes to a view that satisfies
  `S.IsHonest`, with digest input `(dctr, R, msg)`.
* (C1) canonical form, SPEC-A `Spec.Signature` / SPEC-B's decoder round trip: two accepted byte strings
  whose views are `Sig.SameView` are equal (`big/SPEC.md` 9.3).
* (E1) events on oracle inputs, GAME with SPEC-A `Spec.Parse`: `SecondPreimage H sk q` etc. as "`q` is the
  frame of an in-range call that is an event of `S`"; the framing is injective on in-range calls.
* (K1) coverage, SEC-COVER: `S.Covered` against the skeleton's `Covered` on digests (`fsigned_gc`,
  `ChildClosure.derivableFrom_list`); `covered_nonempty` is proved here in the abstract form.

STATUS: every obligation of this list is discharged and the theorem about the frozen programs is proved
(`FrozenMain.lean`: `classification_frozen`, `winning_frozen`). (V1) `SpecVerify.lean` (`verify_eval`,
`verify_qtrace`, `verify_accepts`); (V2) `SpecInstance.lean` (`frozenConv_listForm`, `frozenConv_unrank`);
(V3) `SpecWellFormed.lean` (`wellFormed_frozen`, `decodeDigits_pinned_injective`); (H1) `SpecHonest.lean`
(`keygen_eq`) and the forest half in `SpecSign.lean`; (S1) `SpecSign.lean` (`sign_isHonest_frozen`,
`sign_digest_frozen`); (C1) `SpecCanonical.lean` (`canonical_frozen`); (E1) `Frozen.lean` (`FRange`,
`QEvent`), `Ranges.lean` (`trace_ctr`), `SpecFrames.lean` (one `frame_*` theorem per class,
`layerMatch_pinned`); (K1) the coverage stream's `Sec/Cover/Bridge.lean`, used in `FrozenMain.lean`.
-/

end ShrincsGolfCandidate.BigRung.Sec.Extract

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme.classification_core
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme.classification
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme.classification_events
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme.winning_classification
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme.first_event
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.Scheme.covered_nonempty
