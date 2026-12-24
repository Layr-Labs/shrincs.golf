-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantOver2
import ShrincsGolfCandidate.Match.UnsentBudCost
set_option debug.skipKernelTC true

/-! Addresses of a search and replay under the parent's carry permutation.
The permutation acts only at message offers. The two child searches can
read the same guard repeatedly without changing the replay argument. -/

namespace ShrincsGolfCandidate.S2769.Red.Unsent4

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_hQuery onlyQueries_pure
  onlyQueries_bind onlyQueries_mono)
open ShrincsGolfCandidate.S2769.BudU (TQ FQ tag_TQ tag_FQ tq_ask fq_ask fq_finish only_fill only_full only_search)

def Inside : STree → Query → Prop
  | .ht l tree => TQ l.val tree.val
  | .fts pos => FQ pos.val

def Belongs (t : STree) (q : Query) : Prop :=
  Inside t q ∨ ∃ w a b, t.up = some w ∧ q = msgQ w a b

theorem tag {t : STree} {q : Query} (h : Inside t q) : queryTag q = 0 := by
  cases t with
  | ht l tree => exact tag_TQ l.isLt h
  | fts _ => exact tag_FQ h

theorem msg_tag (w : WotsLeaf) (a b : Node) : queryTag (msgQ w a b) = TAG_H_WOTS :=
  queryTag_wireHWots _ _ _ _ _ _

theorem msgQ_inj {w w' : WotsLeaf} {a b a' b' : Node}
    (h : msgQ w a b = msgQ w' a' b') : w = w' ∧ a = a' ∧ b = b' := by
  have lf (x : WotsLeaf) : x.leaf.val < 4096 :=
    x.leaf.isLt.trans_le ((PkACD.htN_le _).trans (by decide))
  obtain ⟨hl,ht,hf,_,ha,hb⟩ := wireHWots_inj (w.l.isLt.trans (by decide))
    (w'.l.isLt.trans (by decide)) (PkACD.tree_lt _ w.tree) (PkACD.tree_lt _ w'.tree)
    (lf w) (lf w') (by decide) (by decide) h
  refine ⟨?_,ha,hb⟩
  obtain ⟨l,t,f⟩ := w
  obtain ⟨l',t',f'⟩ := w'
  obtain rfl : l = l' := Fin.ext hl
  obtain rfl : t = t' := Fin.ext ht
  obtain rfl : f = f' := Fin.ext hf
  rfl

theorem ask (v : CircuitVals) (t : STree) (k i n : Nat) (a b : Node) :
    Inside t ((ctxOf v t).ask k i n a b) := by
  cases t with
  | ht l tree => exact tq_ask l.isLt (PkACD.tree_lt _ tree) _ _ _ _ _ _
  | fts p => exact fq_ask (p.isLt.trans (by decide)) _ _ _ _ _ _ _

theorem finish (v : CircuitVals) (t : STree) (k i : Nat) (a : BitVec 256) :
    OnlyQueries (Inside t) ((ctxOf v t).finish k i a) := by
  cases t with
  | ht => exact onlyQueries_pure _ _
  | fts p => exact fq_finish (p.isLt.trans (by decide)) _ _ _ _ _

theorem ask_root (w : WotsLeaf) (c : Ctx) (n i : Nat) (a b : Node) :
    (ctxU w c).ask w.sub.height i n a b = msgQ w a b := if_pos rfl

theorem program (v : CircuitVals) (t : STree) : OnlyQueries (Belongs t) (treeProg v t) := by
  unfold treeProg
  cases he : t.up with
  | none =>
    exact onlyQueries_mono (fun _ x => Or.inl x) (only_search (ask v t) (finish v t) _ _)
  | some w =>
    have et : w.sub = t := by
      unfold STree.up at he
      split at he
      · rename_i hx
        cases he
        exact hx.choose_spec
      · cases he
    subst t
    refine only_full (c := ctxU w (ctxOf v w.sub)) (P := Belongs w.sub) ?_ (fun k i a => onlyQueries_mono (fun _ x => Or.inl x)
      (finish v w.sub k i a)) _ _ _
    intro k i n a b
    by_cases hk : k = w.sub.height
    · subst k; exact .inr ⟨w,a,b,he,ask_root ..⟩
    · simp only [ctxU, upCtx, if_neg hk]; exact .inl (ask ..)

/-- A child search has no message offers even though its context contains
the root override. Heights decrease down to zero. -/
theorem child (v : CircuitVals) (w : WotsLeaf) :
    ∀ t k i s, k < w.sub.height →
    OnlyQueries (Inside w.sub) (nextM (ctxU w (ctxOf v w.sub)) t k i s) := by
  have ask' (k : Nat) (hk : k < w.sub.height) (i n : Nat) (a b : Node) :
      Inside w.sub ((ctxU w (ctxOf v w.sub)).ask k i n a b) := by
    simp only [ctxU, upCtx, if_neg hk.ne]
    exact ask ..
  intro t
  induction t with
  | tip r =>
    intro k i s hk
    cases s with
    | tip seen =>
      rw [nextM]; split
      · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (ask' k hk _ _ _ _)) fun a =>
          onlyQueries_bind (finish v w.sub k i a) fun _ => onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
    | join => exact onlyQueries_pure _ _
  | join b n tl tr il ir =>
    intro k i s hk
    cases s with
    | tip => exact onlyQueries_pure _ _
    | join seen l r xs ys q =>
      rw [nextM]; split
      · have hk' : k-1 < w.sub.height := by omega
        refine onlyQueries_bind (only_fill (fun s => il _ _ s hk') (fun s => ir _ _ s hk') _ _) ?_
        rintro ⟨ok,H⟩
        dsimp only
        split
        · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (ask' k hk _ _ _ _)) fun a =>
            onlyQueries_bind (finish v w.sub k i a) fun _ => onlyQueries_pure _ _
        · exact onlyQueries_pure _ _
      · exact onlyQueries_pure _ _


theorem eval_congr {α : Type} {P : Query → Prop} {h h' : Hash}
    (hh : ∀ q, P q → h q = h' q) {p : OracleComp HashSpec α} (hp : OnlyQueries P p) :
    evalWithAnswerFn h p = evalWithAnswerFn h' p := by
  induction p using OracleComp.inductionOn with
  | pure => rfl
  | query_bind q k ih =>
    change P q ∧ ∀ u, OnlyQueries P (k u) at hp
    change evalWithAnswerFn h (k (h q)) = evalWithAnswerFn h' (k (h' q))
    rw [hh q hp.1]
    exact ih _ (hp.2 _)

theorem height (t : STree) : 0 < t.height := by
  cases t with
  | ht l tree => exact (show ∀ l : Fin 4, 0 < htHeight l.val by decide) l
  | fts p => exact Nat.succ_pos _

noncomputable def unshift (h : Hash) (c : Nat) (w : WotsLeaf) : Hash :=
  fun q => (encOffer c w q).symm (h q)

theorem enc_eq {q : Query} (hq : queryTag q = 0) (c : Nat) (w : WotsLeaf) :
    encOffer c w q = Equiv.refl _ := by
  unfold encOffer
  refine if_neg ?_
  rintro ⟨a,b,rfl⟩
  exact absurd ((msg_tag w a b).symm.trans hq) (by decide)

variable (h : Hash) (v : CircuitVals) (sr : SrchTab) (w : WotsLeaf)

theorem decode (a b : Node) :
    decodeHWotsTarget w.l.val (parentCarry v sr w) (h (msgQ w a b)) =
    decodeHWotsTarget w.l.val 0 (unshift h (parentCarry v sr w) w (msgQ w a b)) := by
  rw [← encOffer_decode v sr w a b, unshift, Equiv.apply_symm_apply]

theorem decode0 (hz : w.l.val = 0) (a b : Node) :
    HT0.offer (parentCarry v sr w) (h (msgQ w a b)) =
    HT0.offer 0 (unshift h (parentCarry v sr w) w (msgQ w a b)) := by
  rw [← encOffer_zero v sr w hz a b, unshift, Equiv.apply_symm_apply]

theorem try_congr {h h' : Hash} {c : Ctx} {A A' : Judge} {b k : Nat} {l r : Tr}
    (ef : ∀ H, evalWithAnswerFn h (fillM b (nextM c l (k-1) (2*0)) (nextM c r (k-1) (2*0+1)) (l.cap+r.cap) H) =
      evalWithAnswerFn h' (fillM b (nextM c l (k-1) (2*0)) (nextM c r (k-1) (2*0+1)) (l.cap+r.cap) H))
    (ok : ∀ x y, A (h (c.ask k 0 0 x y)) = A' (h' (c.ask k 0 0 x y)))
    (bad : ∀ x y, A.bad (h (c.ask k 0 0 x y)) = A'.bad (h' (c.ask k 0 0 x y))) :
    ∀ n j H, evalWithAnswerFn h (tryM c A restU b l r k n j H) =
      evalWithAnswerFn h' (tryM c A' restU b l r k n j H) := by
  intro n
  induction n with
  | zero => intro j H; simp [tryM]
  | succ n ih =>
    intro j H
    rw [tryM, tryM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, ef]
    generalize evalWithAnswerFn _ (fillM _ _ _ _ _) = res
    rcases res with ⟨u,l',r',xs,ys,_ | ⟨⟨x,y⟩,qs⟩⟩
    · simp [restU]
    · dsimp only
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind]
      rw [evalWithAnswerFn_hQuery, evalWithAnswerFn_hQuery]
      have es : A.stop j (h (c.ask k 0 0 x.val y.val)) = A'.stop j (h' (c.ask k 0 0 x.val y.val)) := by unfold Judge.stop; rw [bad]
      have el : A.left j (h (c.ask k 0 0 x.val y.val)) = A'.left j (h' (c.ask k 0 0 x.val y.val)) := by unfold Judge.left; rw [bad]
      rw [ok, es, el]
      split <;> [simp; skip]
      split <;> [simp; exact ih _ _]

theorem evalU (ok : List Nat → Bool) :
    evalWithAnswerFn h (realU ok v w (parentCarry v sr w)) =
      evalWithAnswerFn (unshift h (parentCarry v sr w) w) (realU ok v w 0) := by
  unfold realU fullU
  cases w.sub.shape with
  | tip => simp [searchU]
  | join b n l r =>
    apply try_congr
    · intro H
      have hk : w.sub.height - 1 < w.sub.height := by have := height w.sub; omega
      exact eval_congr (fun q hq => by rw [unshift, enc_eq (tag hq)]; rfl)
        (only_fill (fun s => child v w l _ _ s hk) (fun s => child v w r _ _ s hk) _ H)
    · intro x y
      rw [ask_root]
      unfold judgeU
      by_cases hz : w.l.val = 0
      · rw [if_pos hz, if_pos hz]
        dsimp only [PairedVerify.choose0]
        rw [decode0 h v sr w hz]
      · rw [if_neg hz, if_neg hz]
        dsimp only [accU]
        rw [decode]
    · intro x y
      rw [ask_root]
      unfold judgeU
      by_cases hz : w.l.val = 0
      · rw [if_pos hz, if_pos hz]
        dsimp only [PairedVerify.choose0]
        rw [decode0 h v sr w hz]
      · rw [if_neg hz, if_neg hz]
        dsimp only [accU]
        rw [decode]

end ShrincsGolfCandidate.S2769.Red.Unsent4
