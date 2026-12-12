import ShrincsGolfCandidate.Match.RedPkGCalls
import ShrincsGolfCandidate.Match.RedPlantUp2

/-!
# Calls of a search below a leaf of layers 1 to 3 (`UnsentGame.lean`)

`RedPkGCalls.lean` for `callsOf`: two runs with other values below the nonce nodes differ only in the calls at nonce nodes.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkG

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.Unsent4 (ask_node node_ne_msg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

section
variable {c c' : Ctx} {T : Nat → Nat → Nat → Prop} {J : Nat → Nat → Prop}

theorem last_like (A : Judge) {k : Nat} (hJ : J k 0) : ∀ ps j, Like (NodeRel c c' T J) (lastM c A k j ps) (lastM c' A k j ps)
  | [], _ => .pure _
  | p :: ps, j => by
    unfold lastM
    refine (Like.hash (.inr ⟨k, 0, _, _, hJ, rfl, rfl⟩)).bind fun a => ?_
    split_ifs
    exacts [.pure _, .pure _, last_like A hJ ps _]

theorem try_like (A : Judge) {b : Nat} {tl tr : Tr} {k : Nat} (hJ : J k 0) (hl : Cover T J tl (k - 1) 0) (hr : Cover T J tr (k - 1) 1)
    {rest rest' : Nat → Half → OracleComp HashSpec (Option (VT × VT))} (h : ∀ j H, Like (NodeRel c c' T J) (rest j H) (rest' j H)) :
    ∀ n j H, Like (NodeRel c c' T J) (tryM c A rest b tl tr k n j H) (tryM c' A rest' b tl tr k n j H)
  | 0, _, _ => .pure _
  | n + 1, j, H => by
    unfold tryM
    refine (fill_like b (next_like tl _ _ hl) (next_like tr _ _ hr) _ _).bind fun x => ?_
    split
    · exact h _ _
    · refine (Like.hash (.inr ⟨k, 0, _, _, hJ, rfl, rfl⟩)).bind fun a => ?_
      split_ifs
      exacts [.pure _, .pure _, try_like A hJ hl hr h n _ _]

theorem full_like (A : Judge) (t : Tr) {k : Nat} (hJ : J k 0) (hc : CoverTop T J t k) :
    Like (NodeRel c c' T J) (fullU c A t k) (fullU c' A t k) := by
  cases t with
  | tip r => exact .pure _
  | join b n tl tr =>
    refine try_like A hJ hc.1 hc.2 (fun j H => ?_) n _ _
    unfold restU
    split_ifs
    swap
    · exact .pure _
    exact (batch_like tl _ _ hc.1 _).bind fun L => (batch_like tr _ _ hc.2 _).bind fun R => last_like A hJ _ _

theorem cover_mono {T' : Nat → Nat → Nat → Prop} {J' : Nat → Nat → Prop} (hT : ∀ k i n, T k i n → T' k i n) (hJ : ∀ k i, J k i → J' k i) :
    ∀ (t : Tr) (k i : Nat), Cover T J t k i → Cover T' J' t k i
  | .tip _, _, _, h => fun n hn => hT _ _ _ (h n hn)
  | .join _ _ l r, _, _, h => ⟨hJ _ _ h.1, cover_mono hT hJ l _ _ h.2.1, cover_mono hT hJ r _ _ h.2.2⟩
theorem coverTop_mono {T' : Nat → Nat → Nat → Prop} {J' : Nat → Nat → Prop} (hT : ∀ k i n, T k i n → T' k i n) (hJ : ∀ k i, J k i → J' k i) (t : Tr) (k : Nat)
    (h : CoverTop T J t k) : CoverTop T' J' t k := by
  cases t with
  | tip _ => trivial
  | join _ _ l r => exact ⟨cover_mono hT hJ l _ _ h.1, cover_mono hT hJ r _ _ h.2⟩
end

theorem hasNode_lt {t : STree} {k i : Nat} (h : t.HasNode k i) : k < t.height := by cases t <;> exact h.1

/-- The calls of a search below `w`, for two sets of values. -/
theorem callsU_like (ok : List Nat → Bool) (v v' : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) :
    List.Forall₂ (NodeRel (ctxU w (ctxOf v w.sub)) (ctxU w (ctxOf v' w.sub)) (Tip w.sub) fun k i => Inner w.sub k i ∨ k = w.sub.height)
      (callsU ok v f w) (callsU ok v' f w) :=
  (full_like (c := ctxU w (ctxOf v w.sub)) (c' := ctxU w (ctxOf v' w.sub)) (T := Tip w.sub)
    (J := fun k i => Inner w.sub k i ∨ k = w.sub.height) (accU ok w.l.val 0) w.sub.shape (k := w.sub.height) (.inr rfl)
    (coverTop_mono (fun _ _ _ h => h) (fun _ _ h => .inl h) _ _ (tree_cover w.sub)) f 0).2

/-- **A call whose low values agree is made at the same time**, in any tree. -/
theorem callsOf_same {v v' : CircuitVals} {f : TimeN → BitVec 256} {c : NodeCall} (hc : c.Ok)
    (hl : ∀ u, c.t.inputs c.k c.i = some u → labelNode v u.1 = labelNode v' u.1 ∧ labelNode v u.2 = labelNode v' u.2)
    (hl3 : ∀ w, c.t.input3 c.k c.i = some w → labelNode v w = labelNode v' w) {j : Nat}
    (h : (callsOf v f c.t)[j]? = some c.q) : (callsOf v' f c.t)[j]? = some c.q := by
  rcases hu : c.t.up with _ | w
  · rw [callsOf_none hu] at h ⊢; exact srchCalls_same hc hl hl3 h
  rw [callsOf_some hu] at h ⊢
  have ht := up_some hu
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 h
  have hall := callsU_like (skipOK w.l.val) v v' (stream f) w
  have hj' := lt_of_lt_of_eq hj hall.length_eq
  have hr := List.Forall₂.get hall hj hj'
  simp only [List.get_eq_getElem] at hr
  rw [List.getElem?_eq_getElem hj']
  rw [e] at hr
  rcases hr with ⟨k, i, n, ⟨h1, h2, u, h3, h4⟩, eq, eq'⟩ | ⟨k, i, x, y, h1, eq, eq'⟩
  · have hlv : (ctxU w (ctxOf v w.sub)).lv = (ctxOf v w.sub).lv := rfl
    have hlv' : (ctxU w (ctxOf v' w.sub)).lv = (ctxOf v' w.sub).lv := rfl
    rw [hlv, ask_node h1, h4 v] at eq
    rw [hlv', ask_node h1, h4 v'] at eq'
    have h5 : w.sub.isHtTip k i = false → (w.sub.input3 k i).elim 0 (labelNode v) = 0 := fun hf => by
      cases hs : w.sub with
      | ht l tree => rw [hs] at hf; simp only [STree.input3, STree.isHtTip] at hf ⊢; rw [dif_neg (by simp [hf])]; rfl
      | fts _ => rfl
    have hinj := PkACD.nodeCall_inj hc ⟨h1, h2, (fun a => by rw [h3] at a; cases a), h5⟩ eq
    have ek : c.k = k := congrArg NodeCall.k hinj
    have ei : c.i = i := congrArg NodeCall.i hinj
    obtain ⟨l1, l2⟩ := hl u (by rw [ek, ei, ← ht]; exact h3)
    have l3 : (w.sub.input3 k i).elim 0 (labelNode v) = (w.sub.input3 k i).elim 0 (labelNode v') := by
      cases hw : w.sub.input3 k i with
      | none => rfl
      | some w3 => exact hl3 w3 (by rw [ek, ei, ← ht]; exact hw)
    rw [eq', eq, l1, l2, l3]
  · rcases h1 with h1 | hk
    · rw [ask_node h1.1, (inner_ask v h1 x y).1] at eq
      rw [ask_node h1.1, (inner_ask v' h1 x y).1] at eq'
      rw [eq', eq]
    · subst hk
      rw [Unsent4.ask_root] at eq eq'
      rw [eq', eq]

/-- A message call is made at the same time for all values. -/
theorem msg_same {v v' : CircuitVals} {f : TimeN → BitVec 256} {w : WotsLeaf} (h0 : w.l.val ≠ 0) {a b : Node} {j : Nat}
    (h : (callsOf v f w.sub)[j]? = some (msgQ w a b)) : (callsOf v' f w.sub)[j]? = some (msgQ w a b) := by
  rw [callsOf_some (up_sub h0)] at h ⊢
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 h
  have hall := callsU_like (skipOK w.l.val) v v' (stream f) w
  have hj' := lt_of_lt_of_eq hj hall.length_eq
  have hr := List.Forall₂.get hall hj hj'
  simp only [List.get_eq_getElem] at hr
  rw [List.getElem?_eq_getElem hj']
  rw [e] at hr
  rcases hr with ⟨k, i, n, ⟨h1, h2, u, h3, h4⟩, eq, -⟩ | ⟨k, i, x, y, h1, eq, eq'⟩
  · have hlv : (ctxU w (ctxOf v w.sub)).lv = (ctxOf v w.sub).lv := rfl
    rw [hlv, ask_node h1, h4 v] at eq
    exact absurd eq.symm (node_ne_msg ⟨w.sub, k, i, n, labelNode v u.1, labelNode v u.2, (w.sub.input3 k i).elim 0 (labelNode v)⟩ w a b)
  · rcases h1 with h1 | hk
    · rw [ask_node h1.1, (inner_ask v h1 x y).1] at eq
      exact absurd eq.symm (node_ne_msg ⟨w.sub, k, i, 0, x, y, 0⟩ w a b)
    · subst hk
      rw [Unsent4.ask_root] at eq eq'
      rw [eq', eq]

end ShrincsGolfCandidate.S2769.Red.PkG
