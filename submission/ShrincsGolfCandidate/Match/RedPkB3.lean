import ShrincsGolfCandidate.Match.RedPkB2

/-! Saving a different guard step preserves the complete list of reads,
including the repeated suffix after a merge. -/
namespace ShrincsGolfCandidate.S2769.Red.SignU.Save
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)

variable {h : Hash} {c d : Ctx}

def Tape (h : Hash) (M : Change) (n n' : Next) : Prop :=
  ∀ s, asked h (n' (M.state s)) = asked h (n s)

theorem fill_tape {L R : Change} {nl nl' nr nr' : Next}
    (hl : Step h L nl nl') (hr : Step h R nr nr') (al : Tape h L nl nl') (ar : Tape h R nr nr')
    (b : Nat) : ∀ fuel H, asked h (fillM b nl' nr' fuel (queue L R H)) =
      asked h (fillM b nl nr fuel H) := by
  intro fuel
  induction fuel with
  | zero => intro H; simp [fillM]
  | succ n ih =>
    intro H
    rw [fillM, fillM]
    simp only [show (queue L R H).q = H.q.map (Prod.map L.tree R.tree) from rfl, List.isEmpty_map,
      show (queue L R H).xs.length = H.xs.length from List.length_map _,
      show (queue L R H).ys.length = H.ys.length from List.length_map _]
    split
    · simp
    split
    · rw [asked_bind, asked_bind, show (queue L R H).l = L.state H.l from rfl, hl,al]
      rcases evalWithAnswerFn h (nl H.l) with ⟨_ | x, s⟩
      · simp only [Prod.map_apply, Option.map, asked_pure]
      · dsimp only [Prod.map_apply, Option.map]
        rw [← ih]
        simp only [queue, List.map_append, List.map_singleton, left]
    · rw [asked_bind, asked_bind, show (queue L R H).r = R.state H.r from rfl, hr,ar]
      rcases evalWithAnswerFn h (nr H.r) with ⟨_ | y, s⟩
      · simp only [Prod.map_apply, Option.map, asked_pure]
      · dsimp only [Prod.map_apply, Option.map]
        rw [← ih]
        simp only [queue, List.map_append, List.map_singleton, right]

def TraceEq (h : Hash) (c d : Ctx) : Prop :=
  ∀ k i a, asked h (c.finish k i a) = asked h (d.finish k i a)

theorem Same.pull_tape (e : Same h c d) (a : TraceEq h c d) (t : Tr) (k i : Nat) :
    Tape h (changeAt h c k i) (nextM d t k i) (nextM c t k i) := by
  induction t generalizing k i with
  | tip r =>
    intro s
    cases s with
    | join => simp only [changeAt, state, nextM, asked_pure]
    | tip seen =>
      simp only [changeAt, state, nextM]
      split
      · simp only [asked_bind,asked_hQuery,asked_pure,evalWithAnswerFn_hQuery,e.ask,e.lv,a _ _ _]
      · simp
  | join b n tl tr il ir =>
    intro s
    cases s with
    | tip => simp only [changeAt, state, nextM, asked_pure]
    | join seen l r xs ys q =>
      let H : Half := ⟨l,r,xs,ys,q⟩
      have ef := fill (e.pull tl (k-1) (2*i)) (e.pull tr (k-1) (2*i+1)) b (tl.cap + tr.cap) H
      have af := fill_tape (e.pull tl (k-1) (2*i)) (e.pull tr (k-1) (2*i+1))
        (il _ _) (ir _ _) b (tl.cap + tr.cap) H
      dsimp only [queue, changeAt, H] at ef af
      simp only [changeAt, state, nextM]
      split
      · rw [asked_bind, asked_bind, ef, af]
        generalize evalWithAnswerFn h (fillM _ _ _ _ _) = res
        rcases res with ⟨u,l',r',xs',ys',_ | ⟨⟨x,y⟩,qs⟩⟩ <;> cases u <;>
          simp only [Prod.map_apply, queue, id_eq, List.map_cons, List.map_nil, asked_bind,
            asked_pure, asked_hQuery, evalWithAnswerFn_hQuery, val, e.ask, a _ _ _]
      · simp

theorem Same.offers_tape (e : Same h c d) (a : TraceEq h c d)
    (A : Judge) (b : Nat) (tl tr : Tr) (k : Nat) :
    ∀ n j H, asked h (tryM c A restU b tl tr k n j
      (queue (changeAt h c (k-1) 0) (changeAt h c (k-1) 1) H)) =
    asked h (tryM d A restU b tl tr k n j H) := by
  intro n
  induction n with
  | zero => intro j H; simp [tryM]
  | succ n ih =>
    intro j H
    rw [tryM, tryM, asked_bind, asked_bind,
      fill (e.pull tl (k-1) 0) (e.pull tr (k-1) 1),
      fill_tape (e.pull tl (k-1) 0) (e.pull tr (k-1) 1)
        (e.pull_tape a _ _ _) (e.pull_tape a _ _ _)]
    generalize evalWithAnswerFn h (fillM _ _ _ _ _) = res
    rcases res with ⟨u,l,r,xs,ys,_ | ⟨⟨x,y⟩,qs⟩⟩
    · simp only [Prod.map_apply, queue, List.map_nil, restU, asked_pure]
    · simp only [Prod.map_apply, queue, List.map_cons, changeAt, asked_bind,
        val, e.ask, asked_hQuery]
      split
      · rw [asked_pure,asked_pure]
      split
      · rw [asked_pure]
      rw [← ih _ ⟨l,r,xs,ys,qs⟩]
      rfl

theorem Same.full_tape (e : Same h c d) (a : TraceEq h c d) (A : Judge) (t : Tr) (k : Nat) :
    asked h (fullU c A t k) = asked h (fullU d A t k) := by
  cases t with
  | tip => simp [fullU, searchU]
  | join b n tl tr =>
    have he := e.offers_tape a A b tl tr k n SKIP_K ⟨St.init tl, St.init tr, [], [], []⟩
    simp only [queue, changeAt, initial, List.map_nil] at he
    exact he

theorem chain_tape (h : Hash) (p o d i : Nat) : ∀ a s b x,
    asked h (ftsChainM p 0 o d i s (a+b) x) =
    asked h (ftsChainM p 0 o d i s a x) ++
      asked h (ftsChainM p 0 o d i (s+a) b (evalWithAnswerFn h (ftsChainM p 0 o d i s a x))) := by
  intro a
  induction a with
  | zero => simp [ftsChainM]
  | succ a ih =>
    intro s b x
    rw [Nat.succ_add, ftsChainM, ftsChainM, asked_bind, asked_bind, evalWithAnswerFn_bind, ih,
      List.append_assoc, show s+1+a = s+(a+1) by omega]

theorem save_tape (h : Hash) (p o d i e : Nat) (he : e ≤ cap 0 d) (x : Node) :
    asked h (ftsChainSaveM p 0 o d i e x) = asked h (ftsChainM p 0 o d i 0 (cap 0 d) x) := by
  have hh := chain_tape h p o d i (cap 0 d - e) 0 e x
  rw [Nat.sub_add_cancel he, Nat.zero_add] at hh
  rw [ftsChainSaveM, asked_bind, asked_bind, asked_pure, List.append_nil, hh]

theorem fts_tape (h : Hash) (g : GoodDigest) (tops : List (Node × Node)) (k tree lf : Nat) :
    TraceEq h (upCtx (ftsCtx g.pos.nat tops (g.ch.digits 0)) k 0 tree lf)
      (upCtx (ftsCtx g.pos.nat tops []) k 0 tree lf) := by
  intro j i a
  match j with
  | 0 =>
    exact (save_tape h g.pos.nat (i/4) 1 (i%4) _ (S2769.digit_le g.ch (r := 0) (by decide) 1) (chainNodeOf a)).trans
      (save_tape _ _ _ _ _ 0 (Nat.zero_le _) _).symm
  | 1 =>
    exact (save_tape h g.pos.nat (i/2) 0 (i%2) _ (S2769.digit_le g.ch (r := 0) (by decide) 0) (chainNodeOf a)).trans
      (save_tape _ _ _ _ _ 0 (Nat.zero_le _) _).symm
  | _ + 2 => rfl

end ShrincsGolfCandidate.S2769.Red.SignU.Save
