-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentSignBase
import ShrincsGolfCandidate.Match.SkelCorrFts
set_option debug.skipKernelTC true

/-! The selected guard openings depend on the digest. Recompute just those
openings on the selected pair. The endpoints, nonces, and queue order of the
search are unchanged, including on an early twin or a refusal. -/

namespace ShrincsGolfCandidate.S2769.Red.SignU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

namespace Save

structure Change where
  tree : VT → VT
  state : St → St
  val : ∀ t, (tree t).val = t.val

def queue (L R : Change) (H : Half) : Half :=
  ⟨L.state H.l, R.state H.r, H.xs.map L.tree, H.ys.map R.tree, H.q.map (Prod.map L.tree R.tree)⟩

abbrev Next := St → OracleComp HashSpec (Option VT × St)

def Step (h : Hash) (M : Change) (n n' : Next) : Prop :=
  ∀ s, evalWithAnswerFn h (n' (M.state s)) =
    Prod.map (Option.map M.tree) M.state (evalWithAnswerFn h (n s))

theorem left (L R : Change) (b : Nat) (x : VT) (ys : List VT) :
    ((ys.map R.tree).filter fun y => agree b (L.tree x).val y.val).map (fun y => (L.tree x, y)) =
    ((ys.filter fun y => agree b x.val y.val).map (fun y => (x,y))).map (Prod.map L.tree R.tree) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, L.val, R.val]
    split <;> simp only [List.map_cons, Prod.map_apply, L.val] at ih ⊢ <;> rw [ih]

theorem right (L R : Change) (b : Nat) (y : VT) (xs : List VT) :
    ((xs.map L.tree).filter fun x => agree b x.val (R.tree y).val).map (fun x => (x, R.tree y)) =
    ((xs.filter fun x => agree b x.val y.val).map (fun x => (x,y))).map (Prod.map L.tree R.tree) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, L.val, R.val]
    split <;> simp only [List.map_cons, Prod.map_apply, R.val] at ih ⊢ <;> rw [ih]

variable {h : Hash}

theorem fill {L R : Change} {nl nl' nr nr' : Next} (hl : Step h L nl nl') (hr : Step h R nr nr')
    (b : Nat) : ∀ fuel H, evalWithAnswerFn h (fillM b nl' nr' fuel (queue L R H)) =
    Prod.map id (queue L R) (evalWithAnswerFn h (fillM b nl nr fuel H)) := by
  intro fuel
  induction fuel with
  | zero => intro H; simp [fillM, queue]
  | succ n ih =>
    intro H
    rw [fillM, fillM]
    simp only [show (queue L R H).q = H.q.map (Prod.map L.tree R.tree) from rfl, List.isEmpty_map,
      show (queue L R H).xs.length = H.xs.length from List.length_map _,
      show (queue L R H).ys.length = H.ys.length from List.length_map _]
    split
    · simp
    split
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, show (queue L R H).l = L.state H.l from rfl, hl]
      rcases evalWithAnswerFn h (nl H.l) with ⟨_ | x, s⟩
      · simp only [Prod.map_apply, Option.map, evalWithAnswerFn_pure]; rfl
      · dsimp only [Prod.map_apply, Option.map]
        rw [← ih]
        simp only [queue, List.map_append, List.map_singleton, left]
    · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, show (queue L R H).r = R.state H.r from rfl, hr]
      rcases evalWithAnswerFn h (nr H.r) with ⟨_ | y, s⟩
      · simp only [Prod.map_apply, Option.map, evalWithAnswerFn_pure]; rfl
      · dsimp only [Prod.map_apply, Option.map]
        rw [← ih]
        simp only [queue, List.map_append, List.map_singleton, right]


variable (h : Hash) (c : Ctx)

def mid (k i n : Nat) (p : Node × Node) : Node :=
  (evalWithAnswerFn h (c.finish k i (h (c.ask k i n p.1 p.2)))).2

def update : Nat → Nat → VT → VT
  | k, i, .low x n _ => .low x n (mid h c k i n (c.lv k i))
  | k, i, .up x l r _ => .up x (update (k-1) (2*i) l) (update (k-1) (2*i+1) r)
      (mid h c k i 0 (l.val, r.val))

theorem val (k i : Nat) (t : VT) : (update h c k i t).val = t.val := by cases t <;> rfl

def state : Nat → Nat → St → St
  | _, _, .tip xs => .tip xs
  | k, i, .join seen l r xs ys q =>
    let f := update h c (k-1) (2*i)
    let g := update h c (k-1) (2*i+1)
    .join seen (state (k-1) (2*i) l) (state (k-1) (2*i+1) r) (xs.map f) (ys.map g) (q.map (Prod.map f g))

def changeAt (k i : Nat) : Change := ⟨update h c k i, state h c k i, val h c k i⟩

theorem initial (t : Tr) (k i : Nat) : state h c k i (St.init t) = St.init t := by
  induction t generalizing k i with
  | tip => rfl
  | join _ _ _ _ ihl ihr => simp only [St.init, state, ihl, ihr, List.map_nil]

structure Same (d : Ctx) : Prop where
  ask : c.ask = d.ask
  lv : c.lv = d.lv
  finish : ∀ k i a, (evalWithAnswerFn h (c.finish k i a)).1 = (evalWithAnswerFn h (d.finish k i a)).1


variable {h c} {d : Ctx}

theorem Same.pull (e : Same h c d) (t : Tr) (k i : Nat) :
    Step h (changeAt h c k i) (nextM d t k i) (nextM c t k i) := by
  induction t generalizing k i with
  | tip r =>
    intro s
    cases s with
    | join => simp only [changeAt, state, nextM, evalWithAnswerFn_pure]; rfl
    | tip seen =>
      simp only [changeAt, state, nextM]
      split
      · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure,
          e.ask, e.lv, e.finish, Prod.map_apply, state]
        split <;> simp only [Option.map, update, mid]
        rw [e.ask, e.lv]
      · simp only [evalWithAnswerFn_pure]; rfl
  | join b n tl tr ihl ihr =>
    intro s
    cases s with
    | tip => simp only [changeAt, state, nextM, evalWithAnswerFn_pure]; rfl
    | join seen l r xs ys q =>
      let H : Half := ⟨l,r,xs,ys,q⟩
      have ef := fill (ihl (k-1) (2*i)) (ihr (k-1) (2*i+1)) b (tl.cap + tr.cap) H
      dsimp only [queue, changeAt, H] at ef
      simp only [changeAt, state, nextM]
      split
      · rw [evalWithAnswerFn_bind, evalWithAnswerFn_bind, ef]
        generalize evalWithAnswerFn h (fillM _ _ _ _ _) = res
        rcases res with ⟨u, l', r', xs', ys', _ | ⟨⟨x,y⟩,qs⟩⟩ <;> cases u <;>
          simp only [Prod.map_apply, queue, id_eq, List.map_cons, List.map_nil, evalWithAnswerFn_bind,
            evalWithAnswerFn_pure, Option.map, state, evalWithAnswerFn_hQuery, val, e.ask, e.finish]
        split <;> simp only [update, mid]
        rw [e.ask]
      · simp only [evalWithAnswerFn_pure]; rfl


def pair (h : Hash) (c : Ctx) (k : Nat) :=
  Prod.map (update h c (k-1) 0) (update h c (k-1) 1)

theorem Same.offers (e : Same h c d) (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) :
    ∀ n j H, evalWithAnswerFn h (tryM c A restU b tl tr k n j
      (queue (changeAt h c (k-1) 0) (changeAt h c (k-1) 1) H)) =
    (evalWithAnswerFn h (tryM d A restU b tl tr k n j H)).map (pair h c k) := by
  intro n
  induction n with
  | zero => intro j H; simp [tryM]
  | succ n ih =>
    intro j H
    rw [tryM, tryM, evalWithAnswerFn_bind, evalWithAnswerFn_bind,
      fill (e.pull tl (k-1) 0) (e.pull tr (k-1) 1)]
    generalize evalWithAnswerFn h (fillM _ _ _ _ _) = res
    rcases res with ⟨u,l,r,xs,ys,_ | ⟨⟨x,y⟩,qs⟩⟩
    · simp only [Prod.map_apply, queue, List.map_nil, restU, evalWithAnswerFn_pure, Option.map]
    · simp only [Prod.map_apply, queue, List.map_cons, changeAt, evalWithAnswerFn_bind,
        val, e.ask]
      split
      · rw [evalWithAnswerFn_pure, evalWithAnswerFn_pure]; rfl
      split
      · simp
      exact ih _ ⟨l,r,xs,ys,qs⟩

theorem Same.full (e : Same h c d) (A : Judge) (t : Tr) (k : Nat) :
    evalWithAnswerFn h (fullU c A t k) =
    (evalWithAnswerFn h (fullU d A t k)).map (pair h c k) := by
  cases t with
  | tip => simp [fullU, searchU]
  | join b n tl tr =>
    have he := e.offers A b tl tr k n SKIP_K ⟨St.init tl, St.init tr, [], [], []⟩
    simp only [queue, changeAt, initial, List.map_nil] at he
    exact he

theorem fts (h : Hash) (gd : PairedVerify.Item) (tops : List (Node × Node)) (k tree lf : Nat) :
    Same h (upCtx (ftsCtx gd.pos.nat tops (PairedVerify.digits PairedVerify.books gd 0)) k 0 tree lf)
      (upCtx (ftsCtx gd.pos.nat tops []) k 0 tree lf) := by
  refine ⟨rfl, rfl, ?_⟩
  intro j i a
  match j with
  | 0 =>
    exact (Corr.save_fst h (U := 16) (r := 0) (ow := i / 8) (d := 2)
      (e := (PairedVerify.digits PairedVerify.books gd 0).getD 2 0) (PairedVerify.head_bound gd 2) _).trans
      (Corr.save_fst h (e := ([] : List Nat).getD 2 0) (Nat.zero_le _) _).symm
  | 1 =>
    exact (Corr.save_fst h (U := 16) (r := 0) (ow := i / 4) (d := 1)
      (e := (PairedVerify.digits PairedVerify.books gd 0).getD 1 0) (PairedVerify.head_bound gd 1) _).trans
      (Corr.save_fst h (e := ([] : List Nat).getD 1 0) (Nat.zero_le _) _).symm
  | 2 =>
    exact (Corr.save_fst h (U := 16) (r := 0) (ow := i / 2) (d := 0)
      (e := (PairedVerify.digits PairedVerify.books gd 0).getD 0 0) (PairedVerify.head_bound gd 0) _).trans
      (Corr.save_fst h (e := ([] : List Nat).getD 0 0) (Nat.zero_le _) _).symm
  | _ + 3 => rfl

end Save


noncomputable def selected (v : CircuitVals) (sr : SrchTab) : Pairs :=
  fun t => pairA v (sr t) t

theorem carry {v : CircuitVals} {sr : SrchTab} {p : HTPos} {l : Fin 4} {q : VT × VT}
    (hp : selected v sr (here p l) = some q) :
    parentCarry v sr (wotsLeafAt l p) = (auth0Strip l.val (sibling p l.val q)).2 := by
  unfold selected here at hp
  unfold parentCarry
  dsimp only [wotsLeafAt] at hp ⊢
  rw [hp]
  rfl

/-- Inputs of the physical search and its carry-shifted replay. -/
structure Replay (h : Hash) (seed : BitVec 128) (v : CircuitVals) (sr : SrchTab) : Prop where
  ends : ∀ (p : HTPos) (l : Nat) (hl : l < 3),
    (evalWithAnswerFn h (PairedVerify.NewRow.htLeavesM seed l (htTree l p.nat) (some (p.leafAt l)))).1 =
    leafVals v ⟨l, by omega⟩ (wotsLeafAt ⟨l, by omega⟩ p).tree
  owners : ∀ gd : PairedVerify.Item, (evalWithAnswerFn h (PairedVerify.signRounds seed gd ROUNDS [])).1 =
    ownerTops v (posFin gd.pos)
  run : ∀ w : WotsLeaf, evalWithAnswerFn h (realU (skipOK w.l.val) v w (parentCarry v sr w)) =
    selected v sr w.sub

variable {h : Hash} {seed : BitVec 128} {v : CircuitVals} {sr : SrchTab}

theorem Replay.layer_eq (E : Replay h seed v sr) (p : HTPos) (l : Nat) (hl : l < 3)
    (q : VT × VT) (hp : selected v sr (here p ⟨l+1, by omega⟩) = some q) :
    layer h seed p l (sibling p (l+1) q) = selected v sr (here p ⟨l, by omega⟩) := by
  have he := E.run (wotsLeafAt ⟨l+1, by omega⟩ p)
  unfold realU ctxU at he
  rw [carry hp, sub_succ p hl] at he
  unfold layer
  dsimp only
  rw [E.ends p l hl]
  exact he

noncomputable def offered (h : Hash) (seed : BitVec 128) (gd : PairedVerify.Item) (up : Node) :=
  let tops := (evalWithAnswerFn h (PairedVerify.signRounds seed gd ROUNDS [])).1
  let k := gd.pos.uLog + 3
  let c := upCtx (ftsCtx gd.pos.nat tops (PairedVerify.digits PairedVerify.books gd 0)) k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
  evalWithAnswerFn h (fullU c (PairedVerify.choose0 (auth0Strip 0 up).2) (ftsShape gd.pos.uLog) k)

/-- Full equality of selected trees, with just the saved openings replaced. -/
theorem Replay.offered_eq (E : Replay h seed v sr) (gd : PairedVerify.Item) (q : VT × VT)
    (hp : selected v sr (here gd.pos 0) = some q) :
    let k := gd.pos.uLog + 3
    let tops := ownerTops v (posFin gd.pos)
    let c := upCtx (ftsCtx gd.pos.nat tops (PairedVerify.digits PairedVerify.books gd 0)) k 0 (htTree 0 gd.pos.nat) (gd.pos.leafAt 0)
    offered h seed gd (sibling gd.pos 0 q) =
      (selected v sr (.fts (posFin gd.pos))).map (Save.pair h c k) := by
  have he := E.run (wotsLeafAt 0 gd.pos)
  unfold realU ctxU at he
  rw [carry hp, sub_zero] at he
  simp only [ctxOf, STree.shape, STree.height, show (posFin gd.pos).val = gd.pos.nat from rfl, posULog_nat] at he
  rw [judgeU, if_pos (show (wotsLeafAt 0 gd.pos).l.val = 0 from rfl)] at he
  unfold offered
  dsimp only
  rw [E.owners gd, (Save.fts h gd _ _ _ _).full, ← he]
  rfl

theorem offer_none (gd : PairedVerify.Item) (up : Node)
    (e : evalWithAnswerFn h (PairedVerify.tryFts seed gd up) = none) : offered h seed gd up = none := by
  rw [PairedVerify.tryFts, evalWithAnswerFn_bind] at e
  dsimp only at e
  rw [evalWithAnswerFn_bind] at e
  generalize he : evalWithAnswerFn h (fullU _ _ _ _) = s at e
  rcases s with _ | q
  · exact he
  dsimp only at e
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
  cases e

theorem Replay.searches (E : Replay h seed v sr) : Searches (selected v sr) h seed := by
  refine ⟨E.layer_eq, ?_⟩
  intro gd q hp hf
  have he := offer_none _ _ hf
  rw [E.offered_eq gd q hp] at he
  exact Option.map_eq_none_iff.1 he

end ShrincsGolfCandidate.S2769.Red.SignU
