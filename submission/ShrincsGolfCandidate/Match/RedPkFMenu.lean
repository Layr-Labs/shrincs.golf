import ShrincsGolfCandidate.Match.RedPkFJoint
import ShrincsGolfCandidate.Match.RedBillDet6

/-! The two lazy subtrees are interleaved by the search. On success
their final menus include every losing read and contain a unique
producer of the selected endpoint at each node. -/
namespace ShrincsGolfCandidate.S2769.Red.PkF.Menu

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.Match (disc)

variable (h : Hash) (c : Ctx) (A : Judge)

def below (k : Nat) (l r : Lt) := l.log h c (k-1) 0 ++ r.log h c (k-1) 1

def Complete (t u : Tr) (k : Nat) (p : VT × VT) (qs : List Query) :=
  ∃ l r, Fit h c t (k-1) 0 l ∧ Fit h c u (k-1) 1 r ∧
    Alone h c t (k-1) 0 l p.1 ∧ Alone h c u (k-1) 1 r p.2 ∧
    ∀ q, (∀ a b, q ≠ c.ask k 0 0 a b) → (q ∈ qs ↔ q ∈ below h c k l r)

theorem retry {b : Nat} {t u : Tr} {k : Nat} :
    ∀ (n j m s : Nat) (H : Half), Flt h c b t u k 0 m s H →
      (∀ s' < s, (disc (agree b) (E h c t (k-1) 0) (E h c u (k-1) 1) s').length ≤ m) →
      ∀ p, evalWithAnswerFn h (tryM c A restU b t u k n j H) = some p →
        Complete h c t u k p
          (asked h (tryM c A restU b t u k n j H) ++ below h c k (lt H.l) (lt H.r))
  | 0,_,_,_,_,_,_,_,e => by cases e
  | n+1,j,m,s,H,f,hs,p,e => by
    obtain ⟨log,hf⟩ := fill_spec h c (b := b) (next_spec h c t (k-1) (2*0))
      (next_spec h c u (k-1) (2*0+1)) m (t.cap + u.cap) H s f hs (Nat.le_add_right _ _)
    rw [tryM,evalWithAnswerFn_bind] at e
    rw [tryM,asked_bind]
    generalize evalWithAnswerFn h (fillM b (nextM c t (k-1) (2*0))
      (nextM c u (k-1) (2*0+1)) (t.cap+u.cap) H) = z at log hf e ⊢
    obtain ⟨ok,⟨l,r,xs,ys,ps⟩⟩ := z
    rcases hf with ⟨_,hne,s',g,hs'⟩ | ⟨_,he,_⟩
    · dsimp only at hne g e ⊢
      obtain ⟨a,ps,rfl⟩ := List.exists_cons_of_ne_nil hne
      dsimp only at e ⊢
      rw [evalWithAnswerFn_bind,evalWithAnswerFn_hQuery] at e
      rw [asked_bind,asked_hQuery,evalWithAnswerFn_hQuery]
      have move (qs : List Query) (q : Query) (hn : ∀ a b, q ≠ c.ask k 0 0 a b) :
          q ∈ (asked h (fillM b (nextM c t (k-1) 0) (nextM c u (k-1) 1)
              (t.cap+u.cap) H) ++ ([c.ask k 0 0 a.1.val a.2.val] ++ qs)) ++
            below h c k (lt H.l) (lt H.r) ↔ q ∈ qs ++ below h c k (lt l) (lt r) := by
        have hm := log.mem_iff (a := q)
        simp only [below,List.mem_append,List.mem_singleton,hn,false_or] at hm ⊢
        tauto
      split_ifs at e ⊢ with ha ht
      · obtain rfl := Option.some.inj e
        have pm := g.gq a (List.mem_cons_self ..)
        refine ⟨_,_,fit_Lz h c g.l,fit_Lz h c g.r,Inv.alone h c g.l (g.gx _ pm.1),
          Inv.alone h c g.r (g.gy _ pm.2),fun q hq => ?_⟩
        rw [← Inv.lt h c g.l,← Inv.lt h c g.r,asked_pure]
        exact (move [] q hq).trans (by rw [List.nil_append])
      · cases e
      · have hh := g.q
        have hlen : m < (disc (agree b) (E h c t (k-1) 0) (E h c u (k-1) 1) s').length := by
          by_contra hn
          rw [List.drop_eq_nil_of_le (le_of_not_gt hn)] at hh
          cases hh
        rw [List.drop_eq_getElem_cons hlen,List.map_cons] at hh
        obtain ⟨L,R,hl,hr,al,ar,mem⟩ := retry n _ (m+1) s' ⟨l,r,xs,ys,ps⟩
          ⟨g.l,g.r,g.xs,g.ys,(List.cons.inj hh).2,g.gx,g.gy,
           fun p h => g.gq p (List.mem_cons_of_mem _ h),g.lx,g.ly,hlen⟩
          (fun j hj => (hs' j hj).trans (Nat.le_succ m)) p e
        exact ⟨L,R,hl,hr,al,ar,fun q hq => (move _ q hq).trans (mem q hq)⟩
    · dsimp only at he e
      subst ps
      cases e

theorem init_log : ∀ (t : Tr) (k i : Nat), (lt (St.init t)).log h c k i = []
  | .tip _,_,_ => rfl
  | .join _ _ l r,k,i => by simp [St.init,lt,Lt.log,init_log l,init_log r]

theorem full {b n : Nat} {t u : Tr} {k : Nat} {p : VT × VT}
    (e : evalWithAnswerFn h (fullU c A (.join b n t u) k) = some p) :
    Complete h c t u k p (asked h (fullU c A (.join b n t u) k)) := by
  have i0 := inv_init h c (.join b n t u) k 0
  have e0 : ta h c b t u k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  obtain ⟨_,_,_,_,i0⟩ := i0
  rw [e0] at i0
  have hh := retry h c A n _ 0 0 _ i0 (fun _ h => absurd h (Nat.not_lt_zero _)) p e
  simp only [below,init_log,List.append_nil] at hh
  exact hh

open Gate38 (V Pair)
open ShrincsGolfCandidate.S2795.Wire (queryTag)

def quarter (i : Nat) (n : Fin 5) : Node := tv h c 0 i n.val

def half (i : Nat) (n : V) : Node :=
  jv h c 1 i (quarter h c (2*i) n.1,quarter h c (2*i+1) n.2)

def Side (k i : Nat) (x : Node) : Prop :=
  (k = 1 → ∃ n, quarter h c i n = x) ∧ (k = 2 → ∃ n, half h c i n = x)

theorem quarter_mem {t i L x} (ht : All FShape t 0 i)
    (hf : Fit h c t 0 i L) (hx : x ∈ vs h c 0 i L) : ∃ n, quarter h c i n = x := by
  cases t with
  | join => exact (Nat.lt_irrefl _ ht.1).elim
  | tip =>
    cases L with
    | join => exact hf.elim
    | tip =>
      obtain ⟨n,hn,he⟩ := List.mem_map.mp hx
      exact ⟨⟨n,(hf.2.2 _ hn).trans_eq ht.1⟩,he⟩

theorem half_mem {t i L x} (ht : All FShape t 1 i)
    (hf : Fit h c t 1 i L) (hx : x ∈ vs h c 1 i L) : ∃ n, half h c i n = x := by
  cases t with
  | tip => exact absurd ht.2 Nat.one_ne_zero
  | join =>
    cases L with
    | tip => exact hf.elim
    | join =>
      obtain ⟨⟨a,b⟩,hab,e⟩ := List.mem_map.mp hx
      obtain ⟨ha,hb⟩ := hf.2.2.1 _ hab
      obtain ⟨l,rfl⟩ := quarter_mem h c ht.2.1 hf.2.2.2.1 ha
      obtain ⟨r,rfl⟩ := quarter_mem h c ht.2.2 hf.2.2.2.2 hb
      exact ⟨(l,r),e⟩

theorem side_mem {t i k L x} (ht : All FShape t (k-1) i)
    (hf : Fit h c t (k-1) i L) (hx : x ∈ vs h c (k-1) i L) : Side h c k i x := by
  constructor <;> rintro rfl
  · exact quarter_mem h c ht hf hx
  · exact half_mem h c ht hf hx

variable {v : CircuitVals} {p : PosN} {d : NodeCall}

theorem chain_apart (hd : d.Ok) {o j i : Nat} (ho : o < posU p.val)
    (hj : j < 2) (hi : i < 2^(j+1)) :
    ∀ n st x, st + n ≤ cap 0 j → d.q ∉ asked h (ftsChainM p.val 0 o j i st n x)
  | 0,_,_,_ => by rw [ftsChainM,asked_pure]; simp
  | n+1,st,x,hn => by
    let g : GuardRead := ⟨p,⟨o,ho⟩,⟨j,hj⟩,⟨i,hi⟩,⟨st,by change st < cap 0 j; omega⟩,x⟩
    have hh : d.q ≠ g.q := fun e => by
      have hh := PkG.nodeFrame_q hd
      rw [e,(PkG.guard_apart g).1] at hh
      cases hh
    rw [ftsChainM,asked_bind,asked_hQuery,List.mem_append,List.mem_singleton]
    exact not_or.mpr ⟨hh,chain_apart hd ho hj hi n (st+1) _ (by omega)⟩

theorem entry (hb : Below v (.fts p) c) (hd : d.Ok) {k i : Nat}
    (hk : k < posULog p.val+2) (hi : i < 2^(posULog p.val+2-k)) {q : Query}
    (hm : d.q ∈ entryLog h c k i q) : d.q = q := by
  rw [entryLog,List.mem_append,List.mem_singleton,hb.finish] at hm
  refine hm.resolve_right ?_
  match k with
  | 0 =>
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    change d.q ∉ asked h (ftsChainSaveM p.val 0 (i/4) 1 (i%4) 0 _)
    rw [SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _)]
    exact chain_apart h hd (Nat.div_lt_of_lt_mul hi) (by decide)
      (Nat.mod_lt i (by decide : 0 < 4)) _ _ _ (by omega)
  | 1 =>
    rw [show posULog p.val+2-1 = posULog p.val+1 by omega,pow_succ'] at hi
    change d.q ∉ asked h (ftsChainSaveM p.val 0 (i/2) 0 (i%2) 0 _)
    rw [SignU.Save.save_tape _ _ _ _ _ _ (Nat.zero_le _)]
    exact chain_apart h hd (Nat.div_lt_of_lt_mul hi) (by decide)
      (Nat.mod_lt i (by decide : 0 < 2)) _ _ _ (by omega)
  | _+2 => exact List.not_mem_nil

def Box (d : NodeCall) : Prop :=
  Side h c d.k (2*d.i) d.a ∧ Side h c d.k (2*d.i+1) d.b

theorem reads (hb : Below v (.fts p) c) (hd : d.Ok) (hz : 0 < d.k) :
    ∀ (t : Tr) (k i : Nat) (L : Lt),
      k < posULog p.val+2 → i < 2^(posULog p.val+2-k) →
      All FShape t k i → Fit h c t k i L → d.q ∈ L.log h c k i → Box h c d
  | .tip _,_,_,.join ..,_,_,_,hf,_ => hf.elim
  | .join ..,_,_,.tip _,_,_,_,hf,_ => hf.elim
  | .tip n,k,i,.tip l,hk,hi,ht,hf,hm => by
    obtain ⟨n',hn,he⟩ := List.mem_flatMap.mp hm
    have hh := entry h c hb hd hk hi he
    rw [hb.ask _ hk,hb.lv] at hh
    have h0 := ht.2
    subst k
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    let a : Tip := ⟨p,i,n',hi,(hf.2.2 _ hn).trans_eq ht.1⟩
    obtain rfl := PkACD.nodeCall_inj hd (a.ok v) hh
    exact (Nat.lt_irrefl _ hz).elim
  | .join b n l r,k,i,.join ps L R,hk,hi,ht,hf,hm => by
    rw [Lt.log,List.mem_append,List.mem_append] at hm
    have hk0 : 0 < k := ht.1
    have hi' : 2*i+1 < 2^(posULog p.val+2-(k-1)) := by
      rw [show posULog p.val+2-(k-1) = posULog p.val+2-k+1 by omega,pow_succ]
      omega
    rcases hm with hm | hm | hm
    · obtain ⟨ab,hab,he⟩ := List.mem_flatMap.mp hm
      have hh := entry h c hb hd hk hi he
      rw [hb.ask _ hk] at hh
      have ok : NodeCall.Ok ⟨.fts p,k,i,0,ab.1,ab.2⟩ :=
        ⟨⟨hk,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
      obtain rfl := PkACD.nodeCall_inj hd ok hh
      obtain ⟨ha,hr⟩ := hf.2.2.1 _ hab
      exact ⟨side_mem h c ht.2.1 hf.2.2.2.1 ha,side_mem h c ht.2.2 hf.2.2.2.2 hr⟩
    · exact reads hb hd hz l _ _ _ (by omega) (by omega) ht.2.1 hf.2.2.2.1 hm
    · exact reads hb hd hz r _ _ _ (by omega) hi' ht.2.2 hf.2.2.2.2 hm

theorem boxed (hb : Below v (.fts p) c) (hd : d.Ok) (hz : 0 < d.k)
    {t : Tr} {pair : VT × VT}
    (ht : All FShape t (posULog p.val+2) 0)
    (he : evalWithAnswerFn h (fullU c A t (posULog p.val+2)) = some pair)
    (hm : d.q ∈ asked h (fullU c A t (posULog p.val+2)))
    (ha : ∀ a b, d.q ≠ c.ask (posULog p.val+2) 0 0 a b) : Box h c d := by
  cases t with
  | tip => exact absurd ht.2 (by omega)
  | join =>
    obtain ⟨l,r,hl,hr,_,_,mem⟩ := full h c A he
    have hu : 2^(posULog p.val+2-(posULog p.val+2-1)) = 2 := by
      rw [show posULog p.val+2-(posULog p.val+2-1) = 1 by omega]; rfl
    rcases List.mem_append.mp ((mem _ ha).mp hm) with hm | hm
    · exact reads h c hb hd hz _ _ 0 _ (by omega) (by rw [hu];decide) ht.2.1 hl hm
    · exact reads h c hb hd hz _ _ 1 _ (by omega) (by rw [hu];decide) ht.2.2 hr hm

theorem ok (s : PairSite) (ab : Pair) : (s.node ab).Ok := by
  refine ⟨⟨?_,?_⟩,STree.nCap_pos _,fun _ => rfl⟩
  · have hh : 0 < posULog s.pos.val := by unfold posULog; omega
    change 2 - s.depth.val < posULog s.pos.val + 2
    omega
  · have hh : s.owner.val < 2^posULog s.pos.val := s.owner.isLt
    have hi := s.idx.isLt
    change 2^s.depth.val * s.owner.val + s.idx.val < 2^(posULog s.pos.val+2-(2-s.depth.val))
    rw [show posULog s.pos.val+2-(2-s.depth.val) = s.depth.val + posULog s.pos.val by omega,
      pow_add]
    exact (Nat.add_lt_add_left hi _).trans_le (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hh)

def ctx (v : CircuitVals) (p : PosN) : Ctx := ctxU (ftsLeaf p) (ctxOf v (.fts p))

theorem below_ctx (v : CircuitVals) (p : PosN) : Below v (.fts p) (ctx v p) := by
  have hh := below_up v (ftsLeaf p)
  rw [ftsLeaf_sub] at hh
  exact hh

def Reproduces (w : Plant) (p : PosN) (g : Hash) : Prop :=
  let t := STree.fts p
  evalWithAnswerFn g (treeProg w.vals t) = pairA w.vals (w.sr t) t ∧
  asked g (treeProg w.vals t) = (treeRun w.vals (w.sr t) t).tape

theorem reproduces (w : Plant) (p : PosN) : Reproduces w p (w.searchHash (.fts p)) :=
  Memo.realizes _ _ _

/-- Only evaluated reads are masked. Recover their menus from the real
first-read memo, even if the pair itself did not win the search. -/
theorem evaluated {s : PairSite} {w : Plant} {ab : Pair} {r : Reader} {sd : List GoodDigest}
    (hg : Reproduces w s.pos h) (hm : s.masked r sd w ab) :
    Box h (ctx w.vals s.pos) (s.node ab) := by
  let t := STree.fts s.pos
  obtain ⟨_,hit,_,_,_,inp,_⟩ := hm
  obtain ⟨_,hs,_⟩ := Option.bind_eq_some_iff.mp inp
  obtain ⟨pair,hp,_⟩ := Option.bind_eq_some_iff.mp hs
  rw [PairSite.evaluated,← s.node_wire] at hit
  have tape := (HT.Trace.mem_tape (fixedLeaf w.vals) (stream (w.sr t))
    (treeProg w.vals t) [] hit).resolve_left List.not_mem_nil
  have he : evalWithAnswerFn h (treeProg w.vals t) = some pair := hg.1.trans hp
  have ht : (s.node ab).q ∈ asked h (treeProg w.vals t) := hg.2.symm ▸ tape
  have eq : treeProg w.vals t =
      fullU (ctx w.vals s.pos) (accU (skipOK (ftsLeaf s.pos).l.val) (ftsLeaf s.pos).l.val 0)
        t.shape t.height := by
    unfold t
    rw [treeProg,up_fts]
    simp only [realU,ftsLeaf_sub,ctx]
  rw [eq] at he ht
  refine boxed _ _ _ (below_ctx ..) (ok s ab) ?_ (fshape _ _ _ _) he ht ?_
  · change 0 < 2-s.depth.val; omega
  · intro l r e
    have hh := Unsent4.ask_root (ftsLeaf s.pos) (ctxOf w.vals t) 0 0 l r
    rw [ftsLeaf_sub] at hh
    have hc := (Unsent4.tag (PkACD.node_inside (s.node ab))).symm.trans
      ((congrArg queryTag (e.trans hh)).trans (Unsent4.msg_tag ..))
    exact absurd hc (by decide)

end ShrincsGolfCandidate.S2769.Red.PkF.Menu
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2769.Scheme
open PkF.Menu (ctx Reproduces)
open ShrincsGolfCandidate.S2795.Wire (wireBgsGuard)
open ShrincsGolfCandidate.S2795.Scheme (evalWithAnswerFn_hQuery)
noncomputable section

def deckAt (h : Hash) (p o depth idx st n : ℕ) : Deck n :=
  fun i x => h (wireBgsGuard p 0 o depth idx (st+i.val) (node x))

theorem walk_chain (h : Hash) (p o depth idx n st : ℕ) (x : X) :
    node (walk n (deckAt h p o depth idx st n) x) =
    evalWithAnswerFn h (Scheme.ftsChainM p 0 o depth idx st n (node x)) := by
  induction n generalizing st x with
  | zero => rfl
  | succ n ih =>
    have e : Fin.tail (deckAt h p o depth idx st (n+1)) =
        deckAt h p o depth idx (st+1) n := by
      funext i y
      simp only [Fin.tail, deckAt, Fin.val_succ]
      rw [show st + (i.val + 1) = st + 1 + i.val by omega]
    rw [walk, e, Function.comp_apply, ih, Function.comp_apply, node_red,
      Scheme.ftsChainM, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
    rfl

theorem quarter_chain (h : Hash) (p o idx : ℕ) (s : Starts) (i : Digit) :
    node (quarter.ends (deckAt h p o 1 idx 0 6,s) i) =
    evalWithAnswerFn h (Scheme.ftsChainM p 0 o 1 idx 0 6 (chainNodeOf (s i))) := by
  rw [← node_red]
  exact walk_chain h p o 1 idx 6 0 _

/- A table extension is only constrained on the real search by
Reproduces. Its values at other possible inputs can be fresh. -/
variable (h : Hash) (v : CircuitVals) (p : PosN)

def quarterAt (i : ℕ) : Quarter :=
  (deckAt h p.val (i/4) 1 (i%4) 0 6,fun n => h ((ctx v p).ask 0 i n.val
    ((ctx v p).lv 0 i).1 ((ctx v p).lv 0 i).2))

def Loaded (i : ℕ) (z : HalfCoins) : Prop :=
  z.1 = deckAt h p.val (i/2) 0 (i%2) 0 5 ∧
  z.2.1.1 = (fun a => h ((ctx v p).ask 1 i 0 a.1 a.2)) ∧
  z.2.2 = (quarterAt h v p (2*i),quarterAt h v p (2*i+1))

def Stock (o : ℕ) (z : Coin) : Prop :=
  Loaded h v p (2*o) z.2.1 ∧ Loaded h v p (2*o+1) z.2.2

theorem quarter_eq (i : ℕ) (n : Digit) :
    node (quarter.ends (quarterAt h v p i) n) = PkF.Menu.quarter h (ctx v p) i n := by
  let c := ctx v p
  let q := c.ask 0 i n.val (c.lv 0 i).1 (c.lv 0 i).2
  change _ = (evalWithAnswerFn h
    (ftsChainSaveM p.val 0 (i/4) 1 (i%4) 0 (chainNodeOf (h q)))).1
  rw [PkF.finish_zero]
  exact quarter_chain h _ _ _ _ _

theorem keys_eq (i : ℕ) {z : HalfCoins} (hz : Loaded h v p i z) (n : V) :
    keys quarter quarter z.2.2 n =
      (PkF.Menu.quarter h (ctx v p) (2*i) n.1,PkF.Menu.quarter h (ctx v p) (2*i+1) n.2) := by
  rw [hz.2.2]
  exact Prod.ext (quarter_eq ..) (quarter_eq ..)

theorem half_eq (i : ℕ) {z : HalfCoins} (hz : Loaded h v p i z) (b : Bool) (n : V) :
    node ((half b).ends (asSide b z).2 (if b then n.swap else n)) =
      PkF.Menu.half h (ctx v p) i n := by
  rw [side_input,keys_eq h v p i hz,hz.1,hz.2.1,walk_chain,node_red]
  let a := PkF.Menu.quarter h (ctx v p) (2*i) n.1
  let r := PkF.Menu.quarter h (ctx v p) (2*i+1) n.2
  change _ = (evalWithAnswerFn h (ftsChainSaveM p.val 0 (i/2) 0 (i%2) 0
    (chainNodeOf (h ((ctx v p).ask 1 i 0 a r))))).1
  rw [PkF.finish_zero]
  rfl

theorem hit_root (o : OwnerN p.val 0) {z : Coin} (hz : Stock h v p o.val z)
    (u : Bool × Bool) (a : Pair) (hm : PkF.Menu.Box h (ctx v p) ((PairSite.mk p o 0 0).node a)) :
    ProductAt (half u.1) (half u.2) (asRoot u z).2.2 a := by
  obtain ⟨l,hl⟩ := hm.1.2 rfl
  obtain ⟨r,hr⟩ := hm.2.2 rfl
  change PkF.Menu.half h (ctx v p) (2*(1*o.val+0)) l = a.1 at hl
  change PkF.Menu.half h (ctx v p) (2*(1*o.val+0)+1) r = a.2 at hr
  rw [one_mul] at hl hr
  exact ⟨⟨_,(half_eq _ _ _ _ hz.1 u.1 l).trans hl⟩,⟨_,(half_eq _ _ _ _ hz.2 u.2 r).trans hr⟩⟩

theorem hit_half (o : OwnerN p.val 0) {z : Coin} (hz : Stock h v p o.val z)
    (i : Fin 2) (a : Pair) (hm : PkF.Menu.Box h (ctx v p) ((PairSite.mk p o 1 i).node a)) :
    ProductAt quarter quarter (asHalf i z).2.2 a := by
  obtain ⟨l,hl⟩ := hm.1.1 rfl
  obtain ⟨r,hr⟩ := hm.2.1 rfl
  refine (keys_iff ..).mp ⟨(l,r),?_⟩
  have e : Loaded h v p (2*o.val+i.val) ((flipSides (decide (i = 1)) z.2).1) := by
    fin_cases i
    · exact hz.1
    · exact hz.2
  exact (keys_eq _ _ _ _ e (l,r)).trans (Prod.ext hl hr)

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (Gen.unif)
open J8.Extra (first)
open Bgs4.Ext2899.R97
open scoped ENNReal
noncomputable section

variable {Ω B T I K : Type} (e : Ω ≃ B × WorldAt T I) (l r : Side T I K)

/-- The only information used to predict a first probe. -/
def view (w : Ω) : B × Peek T × Peek T × (I × I → Raw) :=
  let v := (e w).2
  ((e w).1,l.peek v.2.1,r.peek v.2.2,fun i => v.1.1 (keys l r v.2 i))

/-- Each world carries a charged external query trace. Stop at the
earliest Cartesian probe, which may precede the first masked guess. -/
def Cross (probe : Ω → ℕ → Pair → Prop) (w : Ω) (n : ℕ) (a : Pair) :=
  probe w n a ∧ ProductAt l r (e w).2.2 a

def FirstCross (probe : Ω → ℕ → Pair → Prop) (w : Ω) (n : ℕ) (a : Pair) :=
  Cross e l r probe w n a ∧ ∀ j < n, ∀ b, ¬ Cross e l r probe w j b

def Determines (probe : Ω → ℕ → Pair → Prop) :=
  ∀ w v, view e l r w = view e l r v → ∀ n a b,
    FirstCross e l r probe w n a → FirstCross e l r probe v n b → a = b

def predict (probe : Ω → ℕ → Pair → Prop) (b : B) : Driver T I ℕ :=
  ⟨0,fun p q f n =>
    (Classical.epsilon fun a => ∃ w, view e l r w = (b,p,q,f) ∧ FirstCross e l r probe w n a,
      fun _ => n+1)⟩

theorem crossing {probe : Ω → ℕ → Pair → Prop} (hd : Determines e l r probe)
    {w : Ω} {Q n : ℕ} {a : Pair} (hn : n < Q) (hc : Cross e l r probe w n a) :
    Slice.event ⟨e,predict e l r probe⟩ l r Q w := by
  classical
  have hex : ∃ j, ∃ b, Cross e l r probe w j b := ⟨n,a,hc⟩
  let j := Nat.find hex
  obtain ⟨b,hb⟩ := Nat.find_spec hex
  have hf : FirstCross e l r probe w j b :=
    ⟨hb,fun i hi x hx => Nat.find_min hex hi ⟨x,hx⟩⟩
  let d := predict e l r probe (e w).1
  let v := (e w).2
  have ht : ∀ i, run (action l r d v) v.1.1 d.init i = i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run,Function.iterate_succ_apply']
      exact congrArg Nat.succ ih
  refine ⟨j,lt_of_le_of_lt (Nat.find_min' hex ⟨a,hc⟩) hn,?_⟩
  change ProductAt l r v.2 (target l r d v j)
  rw [target,ht]
  let P := fun a => ∃ u, view e l r u = view e l r w ∧ FirstCross e l r probe u j a
  obtain ⟨u,hu,ha⟩ := Classical.epsilon_spec (p := P) ⟨b,w,rfl,hf⟩
  change ProductAt l r v.2 (Classical.epsilon P)
  rw [hd u w hu j _ _ ha hf]
  exact hb.2

abbrev Result := Plant × CtrTab × DetSt

def slot (p : PosN) (o : OwnerN p.val 0) : OwnerSlot :=
  (p,⟨o.val,lt_of_lt_of_le o.isLt (posU_le p.val)⟩)

def Private (j : OwnerSlot) (sd : List GoodDigest) (b : ℕ) (u : Bool) : Prop :=
  ¬ EdgeK (posU j.1.val) (hist sd j.1.val) 0 j.2.val 1 (2*b+u.toNat) 6

theorem private_choice (j : OwnerSlot) (sd : List GoodDigest) (b : ℕ)
    (h : ¬ EdgeK (posU j.1.val) (hist sd j.1.val) 0 j.2.val 0 b 5) :
    ∃ u, Private j sd b u := by
  by_cases e : EdgeK (posU j.1.val) (hist sd j.1.val) 0 j.2.val 1 (2*b) 6
  · exact ⟨true,fun h' => h (edgeK_up (d := 0) (by decide) e h')⟩
  · exact ⟨false,e⟩

theorem private_before {j : OwnerSlot} {sd sd' : List GoodDigest} {b : ℕ} {u : Bool}
    (hs : hist sd j.1.val ⊆ hist sd' j.1.val) (h : Private j sd' b u) :
    Private j sd b u := fun e => h (EdgeK.mono hs e)

/-- Ticks include open calls. A check only appears in the detached
record on a closed call. The relation marks the corresponding tick. -/
structure Trace (Ω : Type) where
  out : Ω → Result
  query : Ω → ℕ → Option Query
  marked : Ω → ℕ → Check → Prop

def Trace.Paid (t : Trace Ω) (Q : ℕ) : Prop :=
  ∀ w ch, ch ∈ (t.out w).2.2.checks →
    ∃ n < Q, t.marked w n ch ∧ t.query w n = some ch.2.2.1

def Trace.Until (t : Trace Ω) (Q : ℕ) (w : Ω) (i : ℕ) (ch : Check) :=
  ∃ n < Q, i ≤ n ∧ t.marked w n ch ∧
    first (fun _ x => ch = x) (t.out w)

def Trace.root (t : Trace Ω) (Q : ℕ) (j : OwnerSlot) (u : Bool × Bool)
    (w : Ω) (i : ℕ) (a : Pair) :=
  t.query w i = some (S2795.Wire.wireBgsNode j.1.val 0 j.2.val 0 0 a.1 a.2) ∧
    ∃ ch, t.Until Q w i ch ∧ Private j ch.1 0 u.1 ∧ Private j ch.1 1 u.2

def Trace.lower (t : Trace Ω) (Q : ℕ) (j : OwnerSlot) (k : Fin 2)
    (w : Ω) (i : ℕ) (a : Pair) :=
  t.query w i = some (S2795.Wire.wireBgsNode j.1.val 0 j.2.val 1 k.val a.1 a.2) ∧
    ∃ ch, t.Until Q w i ch ∧
      ∀ b < 2, ¬ EdgeK (posU j.1.val) (hist ch.1 j.1.val) 0 j.2.val 1 (2*k.val+b) 6

variable {A : Type} (t : Trace (Pool A)) (Q : ℕ)

def roots : Roots (Pool A) (Others A × Up) ℕ :=
  sharedRoots fun j u => predict (atSlot j (asRoot u)) (half u.1) (half u.2) (t.root Q j u)

def halves : Halves (Pool A) (Others A × Down) ℕ :=
  sharedHalves fun j k => predict (atSlot j (asHalf k)) quarter quarter (t.lower Q j k)

/-- Deterministic obligations on a coupling of the real transcript.
No independence between private starts and stopping times is assumed. -/
structure Matches : Prop where
  paid : t.Paid Q
  loads : ∀ w p o, ∃ h, PkF.Menu.Reproduces (t.out w).1 p h ∧
    Stock h (t.out w).1.vals p o.val (w.2 (slot p o))
  upper : ∀ j u, Determines (atSlot j (asRoot u)) (half u.1) (half u.2) (t.root Q j u)
  lower : ∀ j k, Determines (atSlot j (asHalf k)) quarter quarter (t.lower Q j k)

theorem at_read {C D : Type} (j : OwnerSlot) (u : Coin ≃ C × D) (w : Pool A) :
    (atSlot j u w).2 = (u (w.2 j)).2 := by
  change (u (takeSlot j w).2).2 = _
  rw [takeSlot_read]

theorem covers (hm : Matches t Q) (w : Pool A)
    (he : first J8.bothHidden (t.out w)) : Global (roots t Q) (halves t Q) Q w := by
  obtain ⟨hb,hr,l,ch,r,eq,hn,hg,s,a,ha,hs⟩ := he
  have mem : ch ∈ (t.out w).2.2.checks := by rw [eq]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨n,hq,hn',he⟩ := hm.paid w ch mem
  rw [← ha] at he
  have firstAt : t.Until Q w n ch := ⟨n,hq,le_rfl,hn',hb,hr,l,ch,r,eq,hn,hg,rfl⟩
  obtain ⟨p,o,d,i⟩ := s
  obtain ⟨h,hp,ht⟩ := hm.loads w p o
  have hx := PkF.Menu.evaluated h hp hs.2
  let j := slot p o
  refine ⟨j,?_⟩
  fin_cases d
  · have hi : i = 0 := Fin.ext (by have hi := i.isLt; change i.val < 1 at hi; change i.val = 0; omega)
    subst i
    obtain ⟨u,hu⟩ := private_choice j ch.1 0 hs.1.1
    obtain ⟨v,hv⟩ := private_choice j ch.1 1 hs.1.2
    refine .inl ⟨(u,v),crossing _ _ _ (hm.upper j (u,v)) hq
      (a := a) ⟨⟨he,ch,firstAt,hu,hv⟩,?_⟩⟩
    rw [at_read]
    exact hit_root h _ p o ht (u,v) a hx
  · refine .inr ⟨i,crossing _ _ _ (hm.lower j i) hq
      (a := a) ⟨⟨he,ch,firstAt,?_⟩,?_⟩⟩
    · intro b h
      interval_cases b
      · exact hs.1.1
      · exact hs.1.2
    · rw [at_read]
      exact hit_half h _ p o ht i a hx

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Red (Gen.unif)
open J8.Extra (first)
open Bgs4.Ext2899.R97
open scoped ENNReal

section
variable {A : Type} [Fintype A] [Nonempty A] {adv : Adversary Sizes69} {Q : ℕ}
    (t : Trace (Pool A)) (h : ∃ _ : Pool A, True)
    (hm : Matches t Q)
    (law : ∀ F : Result → ℝ≥0∞, expectedValue (detExp Q adv) F =
      expectedValue (Gen.unif (fun _ => True) h) (fun w => F (t.out w)))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
include law hm in
theorem both : Pr[first J8.bothHidden | detExp Q adv] ≤
    Q * Security.ofQ J8.Extra.pairs := by
  classical
  rw [probEvent_eq_ev_ind,law]
  refine le_trans ?_ (global_unif (roots t Q) (halves t Q) Q h)
  rw [probEvent_eq_ev_ind]
  refine expectedValue_mono _ fun w => ?_
  by_cases he : first J8.bothHidden (t.out w)
  · rw [ind_of (covers _ _ hm w he)]
    exact ind_le_one _
  · rw [ind_of_not he]; exact bot_le

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

/-! A separate price for unpublished upper reads. Inside a clean
position the predicted location uses only one success bit. Outside
that case charge both predictions at all positions. -/
namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Top
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.Match PkF
open ShrincsGolfCandidate.S2795.Red (Gen.prob_uniform)
open HT.Trace (TwoIn two_unif)
open Finset BigOperators
open scoped ENNReal
noncomputable section

def m : ℝ := J8.Extra.twoInputs

theorem m_nonneg : 0 ≤ m := by
  unfold m
  exact_mod_cast
    (show 0 ≤ J8.Extra.twoInputs by unfold J8.Extra.twoInputs; positivity)

theorem fresh (a : Pair) : pr (fun f => TwoIn f a.1 a.2) ≤ m := by
  classical
  have he := two_unif a.1 a.2
  rw [← J8.Extra.twoInputs_eq,Security.ofQ,Gen.prob_uniform,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_subtype] at he
  refine (ENNReal.ofReal_le_ofReal_iff m_nonneg).mp ?_
  rw [pr_card,ENNReal.ofReal_div_of_pos,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  · exact he
  · exact_mod_cast Fintype.card_pos

variable {Ω K B : Type} {Q : ℕ}

structure Data (Ω K B : Type) (Q : ℕ) where
  split : PosN → Ω ≃ K × Strm
  cells : PosN → Fin 128 → K ≃ B × Sample HalfTables
  alive : PosN → K → Strm → Bool
  predict : PosN → K → Bool → Fin Q → Pair
  loc : Ω → Fin Q → PosN

variable (d : Data Ω K B Q) (p : PosN) (i : Fin Q)

def dirty (k : K) := ∃ j, (half false).Dirty (d.cells p j k).2

def Balance :=
  ∀ p k, ¬ dirty d p k → ∀ b, 1 ≤ 2^28 * pr (fun f => d.alive p k f = b)

/-- A location before a first strike must be predicted with the same
success bit. The two input witnesses use distinct stream coordinates. -/
def Probed (k : K) (f : Strm) :=
  let b := d.alive p k f
  let a := d.predict p k b i
  TwoIn f a.1 a.2 ∧ (¬ dirty d p k →
    ∀ g, d.alive p k g = b → d.loc ((d.split p).symm (k,g)) i = p)

def At (w : Ω) := Probed d p i (d.split p w).1 (d.split p w).2

theorem either (k : K) : pr (Probed d p i k) ≤ 2*m := by
  let P (b : Bool) (f : Strm) := TwoIn f (d.predict p k b i).1 (d.predict p k b i).2
  have h := union_all P m fun b => fresh (d.predict p k b i)
  rw [Fintype.card_bool,Nat.cast_ofNat] at h
  exact (pr_mono fun f hf => ⟨d.alive p k f,hf.1⟩).trans h

theorem clean (h : Balance d) {k : K} (hk : ¬ dirty d p k) :
    pr (Probed d p i k) ≤ 2^28 * m *
      pr (fun f => d.loc ((d.split p).symm (k,f)) i = p) := by
  classical
  rw [partition_pr (d.alive p k),partition_pr (d.alive p k)
    (fun f => d.loc ((d.split p).symm (k,f)) i = p),Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  by_cases he : ∃ f, d.alive p k f = b ∧ Probed d p i k f
  · obtain ⟨f,rfl,hf⟩ := he
    have hu := h p k hk (d.alive p k f)
    have hv := hf.2 hk
    refine (pr_mono (Q := fun g => TwoIn g (d.predict p k (d.alive p k f) i).1
      (d.predict p k (d.alive p k f) i).2)
      (fun g hg => by rw [← hg.1]; exact hg.2.1)).trans
        ((fresh (d.predict p k (d.alive p k f) i)).trans ?_)
    rw [mul_comm _ m,mul_assoc]
    exact le_mul_of_one_le_right m_nonneg (hu.trans
      (mul_le_mul_of_nonneg_left (pr_mono fun g eg => ⟨eg,hv g eg⟩) (by positivity)))
  · refine le_trans (b := 0) ?_ (mul_nonneg (mul_nonneg (by positivity) m_nonneg) (pr_nonneg _))
    exact (pr_mono (Q := fun _ => False) fun f hf => he ⟨f,hf⟩).trans (by simp [pr])

variable [Fintype Ω] [Fintype K] [Fintype B] [Nonempty B]

omit [Fintype Ω] in
theorem dirt : pr (dirty d p) ≤ 128 * (1940 * rate) := by
  have hn : (Fintype.card (Fin 128) : ℝ) = 128 := by simp
  rw [← hn]
  refine union_all (fun j k => (half false).Dirty (d.cells p j k).2) _ fun j => ?_
  rw [pr_equiv (d.cells p j) (fun u => (half false).Dirty u.2),pr_snd]
  exact half_dirty _

theorem at_price (h : Balance d) :
    pr (At d p i) ≤ 2^28 * m * pr (fun w => d.loc w i = p) +
      (128 * (1940 * rate)) * (2*m) := by
  classical
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (dirt d p)
    (mul_nonneg (by positivity) m_nonneg)))
  rw [← pr_equiv (d.split p).symm,← pr_equiv (d.split p).symm (fun w => d.loc w i = p)]
  unfold pr
  conv_rhs => lhs; rhs; rw [ex_prod]
  rw [ex_prod,Finset.mul_expect,Finset.expect_mul,← Finset.expect_add_distrib]
  refine ex_le_ex fun k => ?_
  simp only [At,Equiv.apply_symm_apply]
  by_cases hk : dirty d p k
  · rw [if_pos hk,one_mul]
    exact (either d p i k).trans (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (by positivity) m_nonneg) (pr_nonneg _)))
  · rw [if_neg hk,zero_mul,add_zero]
    exact clean d p i h hk


theorem top_eq :
    2^28 * m + (2:ℝ)^37 * (128 * (1940 * rate) * (2*m)) = J8.Extra.top := by
  unfold J8.Extra.top
  push_cast
  norm_num only [J8.Extra.p,rate,m,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow]
  ring

variable [Nonempty Ω]

theorem tick (h : Balance d) :
    pr (fun w => ∃ p, At d p i w) ≤ (J8.Extra.top : ℝ) := by
  classical
  have hun : pr (fun w => ∃ p, At d p i w) ≤ ∑ p, pr (At d p i) := by
    unfold pr
    rw [← expect_sum_comm]
    refine ex_le_ex fun w => ?_
    split_ifs with he
    · obtain ⟨p,hp⟩ := he
      exact (le_of_eq (if_pos hp).symm).trans (single_le_sum
        (f := fun p => if At d p i w then (1:ℝ) else 0)
          (fun p _ => by split_ifs <;> norm_num) (mem_univ p))
    · exact sum_nonneg fun p _ => by split_ifs <;> norm_num
  have hn : ∑ p, pr (fun w => d.loc w i = p) ≤ 1 := by
    unfold pr
    rw [← expect_sum_comm]
    refine ex_le_const fun w => ?_
    rw [sum_eq_single (d.loc w i)]
    · simp
    · intro p _ hp
      exact if_neg (Ne.symm hp)
    · simp
  refine hun.trans ((sum_le_sum fun p _ => at_price d p i h).trans ?_)
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,card_univ,nsmul_eq_mul,
    show Fintype.card PosN = 2^37 from Fintype.card_fin _,Nat.cast_pow,Nat.cast_ofNat,← top_eq]
  exact add_le_add (mul_le_of_le_one_right (mul_nonneg (by positivity) m_nonneg) hn) le_rfl

/-- The location used in the clean case may be a counterfactual
location. The same location function has to work for every position. -/
def Linked (t : Trace Ω) : Prop :=
  ∀ w i ch, t.marked w i ch → t.query w i = some ch.2.2.1 →
    J8.Extra.first (fun _ x => ch = x) (t.out w) →
    J8.unpublished (t.out w).1 ch → ∀ hi : i < Q, ∃ p, At d p ⟨i,hi⟩ w


theorem layer0 {adv : Adversary Sizes69}
    (t : Trace Ω) (h : ∃ _ : Ω, True) (hp : t.Paid Q) (hc : Balance d) (hl : Linked d t)
    (law : ∀ F : Result → ℝ≥0∞, expectedValue (detExp Q adv) F =
      expectedValue (S2795.Red.Gen.unif (fun _ => True) h) (fun w => F (t.out w))) :
    Pr[J8.Extra.first J8.unpublished | detExp Q adv] ≤ Q * Security.ofQ J8.Extra.top := by
  classical
  let E (w : Ω) := J8.Extra.first J8.unpublished (t.out w)
  have he : pr E ≤ Q * (J8.Extra.top : ℝ) := by
    have hu := union_all (fun i w => ∃ p, At d p i w) J8.Extra.top (fun i => tick d i hc)
    rw [Fintype.card_fin] at hu
    refine le_trans (pr_mono ?_) hu
    rintro w ⟨hb,hr,l,ch,r,eq,hn,hg,hx⟩
    have hmem : ch ∈ (t.out w).2.2.checks := by
      rw [eq]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨n,hq,hn',he⟩ := hp w ch hmem
    exact ⟨⟨n,hq⟩,hl w n ch hn' he ⟨hb,hr,l,ch,r,eq,hn,hg,rfl⟩ hx hq⟩
  have hprob : Pr[J8.Extra.first J8.unpublished | detExp Q adv] =
      Pr[E | S2795.Red.Gen.unif (fun _ => True) h] := by
    rw [Bgs4.Ext2899.R97.probEvent_eq_ev_ind,law,Bgs4.Ext2899.R97.probEvent_eq_ev_ind]
  rw [hprob,unif_pr,Security.ofQ,← ENNReal.ofReal_natCast Q,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal he

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint.Top

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open scoped ENNReal
noncomputable section

/- A common realization for the two events. The links are statements
about physical queries, success bits and the distribution of the trace.
The probability bounds themselves are consequences. -/
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
def Coupled (adv : Adversary Sizes69) (Q : ℕ) :=
  ∃ (A K B : Type) (_ : Fintype A) (_ : Nonempty A) (_ : Fintype K)
      (_ : Fintype B) (_ : Nonempty B) (t : Trace (Pool A)) (h : ∃ _ : Pool A, True)
      (d : Top.Data (Pool A) K B Q),
    Matches t Q ∧ Top.Balance d ∧ Top.Linked d t ∧
    ∀ F : Result → ℝ≥0∞, expectedValue (detExp Q adv) F =
      expectedValue (S2795.Red.Gen.unif (fun _ => True) h) (fun w => F (t.out w))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
theorem paid {adv : Adversary Sizes69} {Q : ℕ} (h : Coupled adv Q) : PairReplay adv Q := by
  obtain ⟨A,K,B,fa,na,fk,fb,nb,t,he,d,hm,hc,hl,law⟩ := h
  exact ⟨(probEvent_or_le _ _ _).trans (add_le_add (both t he hm law)
    (Top.layer0 d t he hm.paid hc hl law))⟩

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint
namespace ShrincsGolfCandidate.S2769.Red.PkF.Menu

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open S2795.Red (asked)
open S2795.Wire (queryTag)

/-- The selected endpoint singles out its physical node input in
the entire log, including reads made while trying failed offers. -/
def Unique (h : Hash) (c : Ctx) (w : Plant) (d : NodeCall) :=
  ∀ x, w.selected d.t d.k d.i = some x → (finishAt h c d.k d.i d.q).1 = x.val →
    w.input d.t d.k d.i = some (d.n,d.a,d.b)

variable {h : Hash} {c : Ctx} {p : PosN} {w : Plant} {d : NodeCall}

theorem unique_log (hb : Below w.vals (.fts p) c) (hd : d.Ok) :
    ∀ (t : Tr) (k i : Nat) (L : Lt) (x : VT),
      k < posULog p.val+2 → i < 2^(posULog p.val+2-k) →
      All FShape t k i → Fit h c t k i L → Alone h c t k i L x →
      w.selected (.fts p) k i = some x → d.q ∈ L.log h c k i → Unique h c w d
  | .tip _,_,_,.join ..,_,_,_,_,hf,_,_,_ => hf.elim
  | .join ..,_,_,.tip _,_,_,_,_,hf,_,_,_ => hf.elim
  | .tip n,k,i,.tip l,x,hk,hi,ht,hf,ha,hx,hm => by
    obtain ⟨n',hn,he⟩ := List.mem_flatMap.mp hm
    have hh := entry h c hb hd hk hi he
    have h0 := ht.2
    subst k
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    let a : Tip := ⟨p,i,n',hi,(hf.2.2 _ hn).trans_eq ht.1⟩
    have eq := hh
    rw [hb.ask _ hk,hb.lv] at eq
    obtain rfl := PkACD.nodeCall_inj hd (a.ok w.vals) eq
    cases x with
    | up => exact ha.elim
    | low v n m =>
      intro y hy hv
      obtain rfl := Option.some.inj (hx.symm.trans hy)
      change (finishAt h c 0 i (a.node w.vals).q).1 = v at hv
      rw [hh] at hv
      have en := ha.2.2.2 _ hn hv
      change w.input (.fts p) 0 i = some (n',(ownerTops w.vals p).getD i 0)
      rw [Plant.input,hx,Option.bind_some,SignU.low_inputs _ _ hi,en]
  | .join b n l r,k,i,.join ps L R,x,hk,hi,ht,hf,ha,hx,hm => by
    cases x with
    | low => exact ha.elim
    | up v xl xr m =>
      rw [Lt.log,List.mem_append,List.mem_append] at hm
      have hk0 : 0 < k := ht.1
      have hi' : 2*i+1 < 2^(posULog p.val+2-(k-1)) := by
        rw [show posULog p.val+2-(k-1) = posULog p.val+2-k+1 by omega,pow_succ]
        omega
      obtain ⟨pair,hp,hsub⟩ := Option.bind_eq_some_iff.mp hx
      have hj := PkH.sub_child (H := posULog p.val+2) (p := pair) (v := v) (m := m) (l := xl) (r := xr)
        (k := k-1) (i := i) (by omega)
        (by rw [Nat.sub_add_cancel hk0]; exact hsub)
      rcases hm with hm | hm | hm
      · obtain ⟨ab,hab,he⟩ := List.mem_flatMap.mp hm
        have hh := entry h c hb hd hk hi he
        have eq := hh
        rw [hb.ask _ hk] at eq
        have ok : NodeCall.Ok ⟨.fts p,k,i,0,ab.1,ab.2⟩ :=
          ⟨⟨hk,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
        obtain rfl := PkACD.nodeCall_inj hd ok eq
        intro y hy hv
        obtain rfl := Option.some.inj (hx.symm.trans hy)
        change (finishAt h c k i _).1 = v at hv
        rw [hh] at hv
        have en := ha.2.2.2.1 ab hab hv
        change w.input (.fts p) k i = some (0,ab)
        rw [Plant.input,hx,en]; rfl
      · exact unique_log hb hd l _ _ _ xl (by omega) (by omega) ht.2.1 hf.2.2.2.1
          ha.2.2.2.2.1 (by rw [Plant.selected,chosenA,hp]; exact hj.1) hm
      · exact unique_log hb hd r _ _ _ xr (by omega) hi' ht.2.2 hf.2.2.2.2
          ha.2.2.2.2.2 (by rw [Plant.selected,chosenA,hp]; exact hj.2) hm

theorem unique_full {t : Tr} {pair : VT × VT} {A : Judge}
    (hb : Below w.vals (.fts p) c) (hd : d.Ok)
    (ht : All FShape t (posULog p.val+2) 0)
    (hp : pairA w.vals (w.sr (.fts p)) (.fts p) = some pair)
    (he : evalWithAnswerFn h (fullU c A t (posULog p.val+2)) = some pair)
    (hm : d.q ∈ asked h (fullU c A t (posULog p.val+2)))
    (ha : ∀ a b, d.q ≠ c.ask (posULog p.val+2) 0 0 a b) : Unique h c w d := by
  cases t with
  | tip => exact absurd ht.2 (by omega)
  | join =>
    obtain ⟨l,r,hl,hr,al,ar,mem⟩ := full h c A he
    have hu : 2^(posULog p.val+2-(posULog p.val+2-1)) = 2 := by
      rw [show posULog p.val+2-(posULog p.val+2-1) = 1 by omega]; rfl
    rcases List.mem_append.mp ((mem _ ha).mp hm) with hm | hm
    · refine unique_log hb hd _ _ 0 _ _ (by omega) (by rw [hu];decide) ht.2.1 hl al ?_ hm
      rw [Plant.selected,chosenA,hp,Option.bind_some,STree.height,PkH.sub_top pair (by omega)]
      rfl
    · refine unique_log hb hd _ _ 1 _ _ (by omega) (by rw [hu];decide) ht.2.2 hr ar ?_ hm
      rw [Plant.selected,chosenA,hp,Option.bind_some,STree.height,PkH.sub_top pair (by omega)]
      rfl

theorem unique {pair : VT × VT} (hd : d.Ok)
    (hp : pairA w.vals (w.sr (.fts p)) (.fts p) = some pair)
    (hit : d.q ∈ callsOf w.vals (w.sr (.fts p)) (.fts p)) :
    Unique (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) w d := by
  let t := STree.fts p
  let h := w.searchHash t
  let c := ctx w.vals p
  have hg := reproduces w p
  have tape := (HT.Trace.mem_tape (fixedLeaf w.vals) (stream (w.sr t))
    (treeProg w.vals t) [] hit).resolve_left List.not_mem_nil
  have he : evalWithAnswerFn h (treeProg w.vals t) = some pair := hg.1.trans hp
  have ht : d.q ∈ asked h (treeProg w.vals t) := hg.2.symm ▸ tape
  have eq : treeProg w.vals t =
      fullU c (accU (skipOK (ftsLeaf p).l.val) (ftsLeaf p).l.val 0) t.shape t.height := by
    unfold t
    rw [treeProg,up_fts]
    simp only [realU,ftsLeaf_sub,c,ctx]
  rw [eq] at he ht
  have hh : ∀ a b, d.q ≠ c.ask t.height 0 0 a b := by
    intro l r e
    have hh := Unsent4.ask_root (ftsLeaf p) (ctxOf w.vals t) 0 0 l r
    rw [ftsLeaf_sub] at hh
    have hc := (Unsent4.tag (PkACD.node_inside d)).symm.trans
      ((congrArg queryTag (e.trans hh)).trans (Unsent4.msg_tag ..))
    exact absurd hc (by decide)
  have hu := unique_full (c := c) (t := t.shape) (below_ctx ..) hd (fshape _ _ _ _) hp he ht hh
  exact hu

end ShrincsGolfCandidate.S2769.Red.PkF.Menu

/-! Relabel a lazy search at its actual addresses. A permutation at a
child has to preserve its parent's matching test. This allows arbitrary
relabeling below the two zero-bit joins. -/
namespace ShrincsGolfCandidate.S2769.Red.PkF.Transport
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (hQuery evalWithAnswerFn_hQuery)

noncomputable section
structure Map where
  node : ℕ → ℕ → Equiv.Perm Node
  key : Query → Query
  domain : Query → Prop
  safe : Query → Prop

namespace Map
variable (f : Map)

def tree : ℕ → ℕ → VT → VT
  | k,i,.low v n m => .low (f.node k i v) n (f.node k i m)
  | k,i,.up v l r m => .up (f.node k i v) (tree (k-1) (2*i) l)
      (tree (k-1) (2*i+1) r) (f.node k i m)

theorem val (k i : ℕ) (x : VT) : (f.tree k i x).val = f.node k i x.val := by
  cases x <;> rfl

def duo (k i : ℕ) := Prod.map (f.tree (k-1) (2*i)) (f.tree (k-1) (2*i+1))
def marked (k i : ℕ) := Prod.map (Prod.map (f.node (k-1) (2*i)) (f.node (k-1) (2*i+1)))
  (f.node k i)

def state : ℕ → ℕ → St → St
  | k,i,.tip s => .tip (s.map (f.node k i))
  | k,i,.join s l r xs ys q =>
      .join (s.map (f.marked k i)) (state (k-1) (2*i) l) (state (k-1) (2*i+1) r)
        (xs.map (f.tree (k-1) (2*i))) (ys.map (f.tree (k-1) (2*i+1))) (q.map (f.duo k i))

def sides (k i : ℕ) (H : Half) : Half :=
  ⟨f.state (k-1) (2*i) H.l,f.state (k-1) (2*i+1) H.r,H.xs.map (f.tree (k-1) (2*i)),
    H.ys.map (f.tree (k-1) (2*i+1)),H.q.map (f.duo k i)⟩

theorem init (t : Tr) : ∀ k i, f.state k i (St.init t) = St.init t := by
  induction t with
  | tip => intros; rfl
  | join _ _ _ _ il ir => intros; simp only [St.init,state,il,ir,List.map_nil]

def respects (k i b : ℕ) := ∀ x y, agree b (f.node (k-1) (2*i) x)
  (f.node (k-1) (2*i+1) y) = agree b x y

theorem test {k i b : ℕ} (h : f.respects k i b) (x y : VT) :
    agree b (f.tree (k-1) (2*i) x).val (f.tree (k-1) (2*i+1) y).val =
      agree b x.val y.val := by rw [val,val,h]

theorem contains (e : Equiv.Perm Node) (l : List Node) (x : Node) :
    (l.map e).contains (e x) = l.contains x := by
  apply Bool.eq_iff_iff.mpr
  simp

variable {f} {h g : Hash} {α β : Type}

def Run (f : Map) (h g : Hash) (a : OracleComp HashSpec α) (b : OracleComp HashSpec α)
    (u : α → α) := (∀ q ∈ asked h a, f.domain q) →
  evalWithAnswerFn g b = u (evalWithAnswerFn h a) ∧
  asked g b = (asked h a).map f.key ∧ ∀ q ∈ asked h a, f.safe q

theorem done {u : α → α} {x y : α} (e : y = u x) : f.Run h g (pure x) (pure y) u :=
  fun _ => ⟨e,rfl,fun _ h => nomatch h⟩

theorem seq {a b : OracleComp HashSpec α} {u : α → α} {v : β → β}
    {k l : α → OracleComp HashSpec β} (ha : f.Run h g a b u)
    (hb : ∀ x, f.Run h g (k x) (l (u x)) v) : f.Run h g (a >>= k) (b >>= l) v := by
  intro hd
  rw [asked_bind] at hd
  obtain ⟨e,t,s⟩ := ha fun q hq => hd q (List.mem_append_left _ hq)
  obtain ⟨e',t',s'⟩ := hb (evalWithAnswerFn h a) fun q hq => hd q (List.mem_append_right _ hq)
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_bind,asked_bind,asked_bind,e,List.map_append,t,t']
  exact ⟨e',rfl,fun q hq => (List.mem_append.mp hq).elim (s q) (s' q)⟩

def step (f : Map) (k i : ℕ) := Prod.map (Option.map (f.tree k i)) (f.state k i)
def queue (f : Map) (k i : ℕ) := Prod.map (id : Bool → Bool) (f.sides k i)
def out (f : Map) (k i : ℕ) := Prod.map (f.node k i) (f.node k i)

theorem fill {k i b : ℕ} {l r : Next} (hb : f.respects k i b)
    (hl : ∀ s, f.Run h g (l s) (l (f.state (k-1) (2*i) s)) (f.step (k-1) (2*i)))
    (hr : ∀ s, f.Run h g (r s) (r (f.state (k-1) (2*i+1) s)) (f.step (k-1) (2*i+1))) :
    ∀ n H, f.Run h g (fillM b l r n H) (fillM b l r n (f.sides k i H)) (f.queue k i)
  | 0,H => by apply done; simp [queue,sides]
  | n+1,H => by
    rw [fillM,fillM]
    simp only [sides,List.isEmpty_map,List.length_map]
    split_ifs
    · exact done rfl
    · refine seq (hl _) ?_
      rintro ⟨_|x,L⟩
      · exact done rfl
      · have eq := fill hb hl hr n {H with l := L,xs := H.xs ++ [x], q := (H.ys.filter fun y => agree b x.val y.val).map fun y => (x,y)}
        simpa only [sides,step,Prod.map,Option.map_some,List.map_append,List.map_cons,List.map_nil,
          List.filter_map,List.map_map,Function.comp_def,duo,f.test hb] using eq
    · refine seq (hr _) ?_
      rintro ⟨_|y,R⟩
      · exact done rfl
      · have eq := fill hb hl hr n {H with r := R,ys := H.ys ++ [y], q := (H.xs.filter fun x => agree b x.val y.val).map fun x => (x,y)}
        simpa only [sides,step,Prod.map,Option.map_some,List.map_append,List.map_cons,List.map_nil,
          List.filter_map,List.map_map,Function.comp_def,duo,f.test hb] using eq

def nodeAt (c : Ctx) (k i : ℕ) (q : Query) := hQuery q >>= c.finish k i
def Entry (f : Map) (h g : Hash) (c : Ctx) (k i : ℕ) (q z : Query) :=
  f.Run h g (nodeAt c k i q) (nodeAt c k i z) (f.out k i)

def Covers (f : Map) (h g : Hash) (c : Ctx) : Tr → ℕ → ℕ → Prop
  | .tip r,k,i =>
    ∀ n < r, let q := c.ask k i n (c.lv k i).1 (c.lv k i).2
             f.Entry h g c k i q q
  | .join b _ l r,k,i =>
    f.respects k i b ∧
    (∀ x y, f.Entry h g c k i (c.ask k i 0 x y)
      (c.ask k i 0 (f.node (k-1) (2*i) x) (f.node (k-1) (2*i+1) y))) ∧
    f.Covers h g c l (k-1) (2*i) ∧ f.Covers h g c r (k-1) (2*i+1)

theorem read {c : Ctx} {k i} {q z} {v : β → β}
    {l r : Node × Node → OracleComp HashSpec β}
    (he : f.Entry h g c k i q z)
    (ht : ∀ a, f.Run h g (l a) (r (f.out k i a)) v) :
    f.Run h g (hQuery q >>= fun a => c.finish k i a >>= l)
      (hQuery z >>= fun a => c.finish k i a >>= r) v := by
  have hh := seq he ht
  simp only [nodeAt,bind_assoc] at hh
  exact hh

theorem pull {c : Ctx} (t : Tr) : ∀ k i, f.Covers h g c t k i →
    ∀ s, f.Run h g (nextM c t k i s) (nextM c t k i (f.state k i s)) (f.step k i) := by
  induction t with
  | tip r =>
    intro k i hc s
    cases s with
    | join => exact done rfl
    | tip seen =>
      rw [state,nextM,nextM,List.length_map]
      split
      · rename_i hn
        refine read (hc _ hn) ?_
        rintro ⟨x,m⟩
        apply done
        simp only [step,Prod.map,contains,state,List.map_append,List.map_cons,List.map_nil]
        split <;> rfl
      · exact done rfl
  | join b n l r il ir =>
    intro k i hc s
    cases s with
    | tip => exact done rfl
    | join seen L R xs ys q =>
      rw [state,nextM,nextM,List.length_map]
      split
      · refine seq (fill hc.1 (il _ _ hc.2.2.1) (ir _ _ hc.2.2.2) _ ⟨L,R,xs,ys,q⟩) ?_
        rintro ⟨_|_,⟨l',r',as,bs,_|⟨⟨x,y⟩,ps⟩⟩⟩
        · exact done rfl
        · exact done rfl
        · exact done rfl
        · simp only [queue,Prod.map,id,sides,List.map_cons,duo,val]
          refine read (hc.2.1 x.val y.val) ?_
          rintro ⟨v,m⟩
          apply done
          have hm : (seen.map (f.marked k i)).map Prod.snd =
              (seen.map Prod.snd).map (f.node k i) := by rw [List.map_map,List.map_map]; rfl
          simp only [step,out,Prod.map,hm,contains,state,List.map_append,List.map_cons,List.map_nil]
          split <;> rfl
      · exact done rfl

theorem offers {c : Ctx} {l r : Tr} {k b : ℕ} (A : Judge)
    (hb : f.respects k 0 b) (hl : f.Covers h g c l (k-1) 0) (hr : f.Covers h g c r (k-1) 1)
    (ht : ∀ x y, f.Run h g (hQuery (c.ask k 0 0 x y))
      (hQuery (c.ask k 0 0 (f.node (k-1) 0 x) (f.node (k-1) 1 y))) id) :
    ∀ n j H, f.Run h g (tryM c A restU b l r k n j H)
      (tryM c A restU b l r k n j (f.sides k 0 H)) (Option.map (f.duo k 0))
  | 0,_,_ => done rfl
  | n+1,j,H => by
    rw [tryM,tryM]
    refine seq (fill hb (pull l _ _ hl) (pull r _ _ hr) _ H) ?_
    rintro ⟨ok,⟨L,R,xs,ys,_|⟨⟨x,y⟩,ps⟩⟩⟩
    · exact done rfl
    · simp only [queue,Prod.map,id,sides,List.map_cons,duo,val,Nat.mul_zero,Nat.zero_add]
      refine seq (ht x.val y.val) fun a => ?_
      dsimp only [id]
      split_ifs
      · exact done rfl
      · exact done rfl
      · exact offers A hb hl hr ht n _ ⟨L,R,xs,ys,ps⟩

theorem full {c : Ctx} {l r : Tr} {k b n : ℕ} (A : Judge)
    (hb : f.respects k 0 b) (hl : f.Covers h g c l (k-1) 0) (hr : f.Covers h g c r (k-1) 1)
    (ht : ∀ x y, f.Run h g (hQuery (c.ask k 0 0 x y))
      (hQuery (c.ask k 0 0 (f.node (k-1) 0 x) (f.node (k-1) 1 y))) id) :
    f.Run h g (fullU c A (.join b n l r) k) (fullU c A (.join b n l r) k)
      (Option.map (f.duo k 0)) := by
  have hh := offers A hb hl hr ht n SKIP_K ⟨St.init l,St.init r,[],[],[]⟩
  simp only [sides,init,List.map_nil] at hh
  exact hh

open PkH
variable (f)

theorem sub (p : VT × VT) {H : ℕ} :
    ∀ n k i : ℕ, k+n+1 = H → i < 2^(H-k) →
    subAt H (f.duo H 0 p) k i = (subAt H p k i).map (f.tree k i)
  | 0,k,i,hk,hi => by
    rw [show H-k = 1 by omega] at hi
    rw [sub_top _ hk, sub_top _ hk, duo, show H-1 = k by omega]
    interval_cases i <;> rfl
  | n+1,k,i,hk,hi => by
    have hu : i/2 < 2^(H-(k+1)) := by
      rw [show H-k = H-(k+1)+1 by omega, pow_succ] at hi; omega
    rw [sub_step _ (by omega),sub_step p (by omega),sub p n (k+1) _ (by omega) hu]
    cases subAt H p (k+1) (i/2) with
    | none => rfl
    | some x =>
      cases x with
      | low => rfl
      | up =>
        simp only [Option.map_some,Option.bind_some,tree,kid,Nat.add_sub_cancel]
        split
        · rename_i h; rw [Nat.testBit_zero,decide_eq_true_eq] at h
          rw [show 2*(i/2)+1 = i by omega]
        · rename_i h; rw [Nat.testBit_zero,decide_eq_true_eq] at h
          rw [show 2*(i/2) = i by omega]

theorem sub_map (p : VT × VT) (H k i : ℕ) :
    ∃ j, subAt H (f.duo H 0 p) k i = (subAt H p k i).map (f.tree k j) := by
  by_cases hk : k < H
  · have eq : route (H-k) i = route (H-k) (i % 2^(H-k)) := by
      unfold route
      apply List.map_congr_left
      intro j hj
      rw [List.mem_reverse,List.mem_range] at hj
      simp [Nat.testBit_mod_two_pow,hj]
    refine ⟨i % 2^(H-k),?_⟩
    have he (z : VT × VT) : subAt H z k i = subAt H z k (i % 2^(H-k)) := by unfold subAt; rw [eq]
    rw [he,he p]
    exact f.sub p (H-k-1) k _ (by omega) (Nat.mod_lt _ (by positivity))
  · exact ⟨0,by simp [subAt,Nat.sub_eq_zero_of_le (le_of_not_gt hk),route]⟩
end Map

open Memo
variable {α : Type} (C : Fixed) (s : ℕ → Raw)

theorem fold_run (p : OracleComp HashSpec α) (ks : List Query) :
    (run C s p ks).tape.foldl (Memo.insert C) ks = (run C s p ks).keys := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => rfl
  | query_bind q k ih => exact ih _ _

theorem fold_extends (qs ks : List Query) : ks <+: qs.foldl (Memo.insert C) ks := by
  induction qs generalizing ks with
  | nil => exact List.prefix_rfl
  | cons q qs ih =>
    refine List.IsPrefix.trans ?_ (ih (Memo.insert C ks q))
    unfold Memo.insert
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

theorem fold_first (qs ks : List Query) (q : Query) (he : C q = none) :
    (qs.foldl (Memo.insert C) (Memo.insert C ks q))[ks.idxOf q]? = some q := by
  obtain ⟨l,e⟩ := fold_extends C qs (Memo.insert C ks q)
  rw [← e]
  by_cases hq : q ∈ ks
  · rw [show Memo.insert C ks q = ks by simp [Memo.insert,hq],
      List.getElem?_append_left (List.idxOf_lt_length_iff.mpr hq),List.getElem?_idxOf hq]
  · rw [show Memo.insert C ks q = ks ++ [q] by simp [Memo.insert,he,hq],
      List.idxOf_eq_length hq,List.append_assoc,List.getElem?_append_right le_rfl]
    simp

theorem inverse (p : OracleComp HashSpec α) (ks : List Query) (g : Hash)
    (he : g = oracle C s ((asked g p).foldl (Memo.insert C) ks))
    (hn : ((asked g p).foldl (Memo.insert C) ks).Nodup) :
    (run C s p ks).out = evalWithAnswerFn g p ∧ (run C s p ks).tape = asked g p := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact ⟨rfl,rfl⟩
  | query_bind q k ih =>
    let qs := asked g (k (g q))
    let keys := qs.foldl (Memo.insert C) (Memo.insert C ks q)
    have hq : answer C s ks q = g q := by
      have hh : g q = oracle C s keys q := congrFun he q
      rw [hh,oracle,answer,answer]
      cases e : C q with
      | some => rfl
      | none =>
        have hmem : keys[ks.idxOf q]? = some q := fold_first C qs ks q e
        obtain ⟨hlt,hx⟩ := List.getElem?_eq_some_iff.mp hmem
        have hi : keys.idxOf keys[ks.idxOf q] = ks.idxOf q := hn.idxOf_getElem _ hlt
        rw [hx] at hi; rw [hi]
    have hi := ih (g q) (Memo.insert C ks q) he hn
    erw [Memo.query]
    dsimp only
    rw [hq]
    exact ⟨hi.1,congrArg (q :: ·) hi.2⟩

theorem fold_map (u : Query → Query) (hu : Function.Injective u)
    (hc : ∀ q, C (u q) = C q) (qs ks : List Query) :
    (qs.map u).foldl (Memo.insert C) (ks.map u) = (qs.foldl (Memo.insert C) ks).map u := by
  induction qs generalizing ks with
  | nil => rfl
  | cons q qs ih =>
    have hh : (ks.map u).contains (u q) = ks.contains q := by
      apply Bool.eq_iff_iff.mpr; simp [hu.eq_iff]
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,← ih]
    simp only [Memo.insert,hc,hh]
    split <;> simp

theorem rerun (p : OracleComp HashSpec α) (s' : ℕ → Raw)
    (u : Query → Query) (hu : Function.Injective u) (hc : ∀ q, C (u q) = C q)
    (t : α → α) (g : Hash) (hg : g = oracle C s' ((run C s p []).keys.map u))
    (hv : evalWithAnswerFn g p = t (run C s p []).out)
    (ht : asked g p = (run C s p []).tape.map u) :
    (run C s' p []).out = t (run C s p []).out ∧
    (run C s' p []).keys = (run C s p []).keys.map u := by
  have he : (asked g p).foldl (Memo.insert C) [] = (run C s p []).keys.map u := by
    rw [ht,← List.map_nil (f := u),fold_map C u hu hc,List.map_nil,fold_run]
  obtain ⟨o,k⟩ := inverse C s' p [] g (by rw [he,hg])
    (by rw [he]; exact (distinct C s p [] (by simp)).map hu)
  exact ⟨o.trans hv,by rw [← fold_run,k,he]⟩

end
end ShrincsGolfCandidate.S2769.Red.PkF.Transport

namespace ShrincsGolfCandidate.S2769.Red.PkF.Menu
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Signer
open S2795.Red (asked)
open S2795.Wire (queryTag)
open PkH
noncomputable section

variable {w : Plant} {p : PosN}
local notation "T" => STree.fts p
local notation "C" => ctx w.vals p
local notation "H" => w.searchHash T
local notation "K" => (posULog p.val+2)
local notation "readsAt" => callsOf w.vals (w.sr T) T

def recorded (w : Plant) (p : PosN) (q : Query) :=
  (∀ a b, q ≠ (ctx w.vals p).ask (posULog p.val+2) 0 0 a b) →
    q ∈ asked (w.searchHash (.fts p)) (treeProg w.vals (.fts p))

theorem recorded_mem {q} (hq : recorded w p q) (hf : fixedLeaf w.vals q = none)
    (ht : queryTag q = 0) : q ∈ readsAt := by
  refine Memo.on_tape _ _ _ [] _ hf ?_
  change q ∈ (treeRun w.vals (w.sr T) T).tape
  rw [← (reproduces w p).2]
  apply hq
  intro x y he
  have hh := Unsent4.ask_root (ftsLeaf p) (ctxOf w.vals T) 0 0 x y
  rw [ftsLeaf_sub] at hh
  exact absurd (ht.symm.trans ((congrArg queryTag (he.trans hh)).trans (Unsent4.msg_tag ..))) (by decide)

def SelectedLog (w : Plant) (p : PosN) (k i : ℕ) (x : VT) :=
  ∃ t L, All FShape t k i ∧ Alone (w.searchHash (.fts p)) (ctx w.vals p) t k i L x ∧
    ∀ q ∈ L.log (w.searchHash (.fts p)) (ctx w.vals p) k i, recorded w p q

theorem selected_log {pair : VT × VT}
    (hp : pairA w.vals (w.sr T) T = some pair) :
    ∀ n k i : ℕ, k+n+1 = K → i < 2^(K-k) → ∀ x, subAt K pair k i = some x →
      SelectedLog w p k i x
  | 0,k,i,hk,hi,x,hx => by
    have hg := reproduces w p
    have he := hg.1.trans hp
    let A := accU (skipOK (ftsLeaf p).l.val) (ftsLeaf p).l.val 0
    have eq : treeProg w.vals T = fullU C A (T).shape K := by
      rw [treeProg,up_fts]
      simp only [realU,ftsLeaf_sub,ctx,A]; rfl
    rw [eq] at he
    have ht : All FShape (T).shape K 0 := fshape _ _ _ _
    cases et : (T).shape with
    | tip => rw [et] at ht; exact absurd ht.2 (by omega)
    | join b n t u =>
      rw [et] at ht he eq
      obtain ⟨l,r,_,_,hl,hr,mem⟩ := full _ _ _ he
      rw [show K-k = 1 by omega] at hi
      rw [sub_top pair hk] at hx
      have hh (q) (h : q ∈ below H C K l r) : recorded w p q := by
        intro ha
        rw [eq]; exact (mem _ ha).mpr h
      rw [show k = K-1 by omega]
      interval_cases i
      · obtain rfl : pair.1 = x := Option.some.inj hx
        exact ⟨t,l,ht.2.1,hl,fun q hq => hh q (List.mem_append_left _ hq)⟩
      · obtain rfl : pair.2 = x := Option.some.inj hx
        exact ⟨u,r,ht.2.2,hr,fun q hq => hh q (List.mem_append_right _ hq)⟩
  | n+1,k,i,hk,hi,x,hx => by
    rw [sub_step _ (by omega)] at hx
    obtain ⟨y,hy,hxy⟩ := Option.bind_eq_some_iff.mp hx
    have hu : i/2 < 2^(K-(k+1)) := by
      rw [show K-k = K-(k+1)+1 by omega,pow_succ] at hi; omega
    obtain ⟨t,L,hS,he,hm⟩ := selected_log hp n (k+1) _ (by omega) hu y hy
    cases y with
    | low => cases hxy
    | up _ a b =>
      cases t with
      | tip => cases L <;> exact he.elim
      | join _ _ l r =>
        cases L with
        | tip => exact he.elim
        | join ps A B =>
          rw [kid,Nat.testBit_zero] at hxy
          simp only [Lt.log,List.mem_append,Nat.add_sub_cancel] at hm
          split at hxy
          · rename_i h; rw [decide_eq_true_eq] at h
            obtain rfl := Option.some.inj hxy
            nth_rw 1 [← show 2*(i/2)+1 = i by omega]
            exact ⟨r,B,hS.2.2,he.2.2.2.2.2,fun q e => hm q (.inr (.inr e))⟩
          · rename_i h; simp only [decide_eq_true_eq] at h
            obtain rfl := Option.some.inj hxy
            nth_rw 1 [← show 2*(i/2) = i by omega]
            exact ⟨l,A,hS.2.1,he.2.2.2.2.1,fun q e => hm q (.inr (.inl e))⟩

theorem logged {k i n a b} (hk : k < K) (hi : i < 2^(K-k))
    (hu : w.input T k i = some (n,a,b)) :
    ∀ q ∈ entryLog H (ctxOf w.vals T) k i ((T).ask k i n a b), recorded w p q := by
  obtain ⟨x,hx,he⟩ := Option.bind_eq_some_iff.mp hu
  obtain ⟨pair,hp,hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨t,L,hs,ha,hm⟩ := selected_log hp (K-k-1) k i (by omega) hi x hx
  have hb := below_ctx w.vals p
  intro q hq
  have ht : q ∈ entryLog H C k i ((C).ask k i n a b) := by
    rw [entryLog,hb.ask _ hk,hb.finish]; exact hq
  apply hm
  cases t <;> cases L <;> cases x <;> try exact ha.elim
  · have hh := hs.2
    subst k
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    rw [SignU.low_inputs _ _ hi] at he
    have ee := Option.some.inj he
    obtain ⟨rfl,es⟩ := Prod.mk.inj ee
    rw [← show _ = a from congrArg Prod.fst es,← show _ = b from congrArg Prod.snd es] at ht
    rw [Lt.log]
    refine List.mem_flatMap.mpr ⟨_,ha.2.2.1,?_⟩
    rw [hb.lv]; exact ht
  · rw [madeOf] at he
    have ee := Option.some.inj he
    obtain ⟨rfl,es⟩ := Prod.mk.inj ee
    rw [← show _ = a from congrArg Prod.fst es,← show _ = b from congrArg Prod.snd es] at ht
    rw [Lt.log]
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,ha.2.2.1,ht⟩)

/-- The selected entry is on the physical tape. For a losing pair,
retain the two actual seed queries that produced its inputs. -/
def Supplied (w : Plant) (p : PosN) (k i : ℕ) (x : Node) :=
  ∃ n l r, (STree.fts p).ask k i n l r ∈ callsOf w.vals (w.sr (.fts p)) (.fts p) ∧
    (finishAt (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) k i
      ((STree.fts p).ask k i n l r)).1 = x ∧
    (k = 0 → n < 5 ∧ (l,r) = (ctxOf w.vals (.fts p)).lv 0 i) ∧
    (k = 1 → n = 0 ∧ (∃ j, quarter (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) (2*i) j = l) ∧
      (∃ j, quarter (w.searchHash (.fts p)) (ctxOf w.vals (.fts p)) (2*i+1) j = r))

theorem quarter_ctx (i : ℕ) (j : Fin 5) : quarter H C i j = quarter H (ctxOf w.vals T) i j := by
  have hb := below_ctx w.vals p
  unfold quarter tv tipOut finishAt
  rw [hb.lv,hb.ask _ (Nat.zero_lt_succ _),hb.finish]

theorem supplies {t k i L x} (hk : k < K) (hi : i < 2^(K-k)) (ht : All FShape t k i)
    (hf : Fit H C t k i L) (hm : ∀ q ∈ L.log H C k i, recorded w p q)
    (hx : x ∈ vs H C k i L) : Supplied w p k i x := by
  have hb := below_ctx w.vals p
  have read {n a b} (ho : NodeCall.Ok ⟨T,k,i,n,a,b⟩)
      (hq : (C).ask k i n a b ∈ L.log H C k i) : (T).ask k i n a b ∈ readsAt := by
    have hr := hm _ hq
    rw [hb.ask _ hk] at hr
    exact recorded_mem hr (by simp [fixedLeaf,show frame ((T).ask k i n a b) = none from PkG.frame_node ho])
      (Unsent4.tag (PkACD.node_inside ⟨T,k,i,n,a,b⟩))
  cases t <;> cases L <;> try exact hf.elim
  · have hh := ht.2; subst k
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hx
    have hlt : n < 5 := (hf.2.2 _ hn).trans_eq ht.1
    let a : Tip := ⟨p,i,n,hi,hlt⟩
    refine ⟨n,((C).lv 0 i).1,((C).lv 0 i).2,read ?_ ?_,?_,fun _ => ⟨hlt,?_⟩,by simp⟩
    · rw [hb.lv]; exact a.ok w.vals
    · exact List.mem_flatMap.mpr ⟨_,hn,List.mem_append_left _ List.mem_cons_self⟩
    · unfold tv tipOut finishAt
      rw [hb.ask _ hk,hb.finish]; rfl
    · rw [hb.lv]
  · have hk' := ht.1
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hx
    refine ⟨0,a,b,read ⟨⟨hk,hi⟩,STree.nCap_pos _,fun _ => rfl⟩ ?_,?_,fun e => ?_,?_⟩
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,hab,List.mem_append_left _ List.mem_cons_self⟩)
    · unfold jv joinOut finishAt
      rw [hb.ask _ hk,hb.finish]; rfl
    · exact absurd e (Nat.ne_of_gt hk')
    · rintro rfl
      obtain ⟨ha,hb⟩ := hf.2.2.1 _ hab
      obtain ⟨j,hj⟩ := quarter_mem _ _ ht.2.1 hf.2.2.2.1 ha
      obtain ⟨m,hm⟩ := quarter_mem _ _ ht.2.2 hf.2.2.2.2 hb
      exact ⟨rfl,⟨j,(quarter_ctx ..).symm.trans hj⟩,m,(quarter_ctx ..).symm.trans hm⟩

def BothInputs (w : Plant) (p : PosN) (d : NodeCall) :=
  Supplied w p (d.k-1) (2*d.i) d.a ∧ Supplied w p (d.k-1) (2*d.i+1) d.b

variable {d : NodeCall}
theorem children_log (hb : Below w.vals (.fts p) C) (hd : d.Ok) (hz : 0 < d.k) :
    ∀ (t : Tr) (k i : Nat) (L : Lt),
      k < posULog p.val+2 → i < 2^(posULog p.val+2-k) →
      All FShape t k i → Fit H C t k i L → d.q ∈ L.log H C k i →
      (∀ q ∈ L.log H C k i, recorded w p q) → BothInputs w p d
  | .tip _,_,_,.join ..,_,_,_,hf,_,_ => hf.elim
  | .join ..,_,_,.tip _,_,_,_,hf,_,_ => hf.elim
  | .tip n,k,i,.tip l,hk,hi,ht,hf,hm,hlog => by
    obtain ⟨n',hn,he⟩ := List.mem_flatMap.mp hm
    have hh := entry H C hb hd hk hi he
    rw [hb.ask _ hk,hb.lv] at hh
    have h0 := ht.2
    subst k
    rw [Nat.sub_zero,pow_add,Nat.mul_comm] at hi
    let a : Tip := ⟨p,i,n',hi,(hf.2.2 _ hn).trans_eq ht.1⟩
    obtain rfl := PkACD.nodeCall_inj hd (a.ok w.vals) hh
    exact (Nat.lt_irrefl _ hz).elim
  | .join b n l r,k,i,.join ps L R,hk,hi,ht,hf,hm,hlog => by
    simp only [Lt.log,List.mem_append] at hm hlog
    have hk0 : 0 < k := ht.1
    have hi' : 2*i+1 < 2^(posULog p.val+2-(k-1)) := by
      rw [show posULog p.val+2-(k-1) = posULog p.val+2-k+1 by omega,pow_succ]
      omega
    rcases hm with hm | hm | hm
    · obtain ⟨ab,hab,he⟩ := List.mem_flatMap.mp hm
      have hh := entry H C hb hd hk hi he
      rw [hb.ask _ hk] at hh
      have ok : NodeCall.Ok ⟨.fts p,k,i,0,ab.1,ab.2⟩ :=
        ⟨⟨hk,hi⟩,STree.nCap_pos _,fun _ => rfl⟩
      obtain rfl := PkACD.nodeCall_inj hd ok hh
      obtain ⟨ha,hr⟩ := hf.2.2.1 _ hab
      exact ⟨supplies (k:=k-1) (i:=2*i) (by omega) (by omega) ht.2.1 hf.2.2.2.1 (fun _ h => hlog _ (.inr (.inl h))) ha,
        supplies (k:=k-1) (i:=2*i+1) (by omega) hi' ht.2.2 hf.2.2.2.2 (fun _ h => hlog _ (.inr (.inr h))) hr⟩
    · exact children_log hb hd hz l _ _ _ (by omega) (by omega) ht.2.1 hf.2.2.2.1 hm (fun _ h => hlog _ (.inr (.inl h)))
    · exact children_log hb hd hz r _ _ _ (by omega) hi' ht.2.2 hf.2.2.2.2 hm (fun _ h => hlog _ (.inr (.inr h)))

theorem both_inputs {pair : VT × VT} (hd : d.Ok) (hz : 0 < d.k)
    (hp : pairA w.vals (w.sr (.fts p)) (.fts p) = some pair)
    (hit : d.q ∈ callsOf w.vals (w.sr (.fts p)) (.fts p)) :
    BothInputs w p d := by
  let t := STree.fts p
  let h := w.searchHash t
  let c := ctx w.vals p
  have hg := reproduces w p
  have tape := (HT.Trace.mem_tape (fixedLeaf w.vals) (stream (w.sr t))
    (treeProg w.vals t) [] hit).resolve_left List.not_mem_nil
  have he : evalWithAnswerFn h (treeProg w.vals t) = some pair := hg.1.trans hp
  have ht : d.q ∈ asked h (treeProg w.vals t) := hg.2.symm ▸ tape
  have eq : treeProg w.vals t =
      fullU c (accU (skipOK (ftsLeaf p).l.val) (ftsLeaf p).l.val 0) t.shape t.height := by
    unfold t
    rw [treeProg,up_fts]
    simp only [realU,ftsLeaf_sub,c,ctx]
  rw [eq] at he ht
  have hh : ∀ a b, d.q ≠ c.ask t.height 0 0 a b := by
    intro l r e
    have hh := Unsent4.ask_root (ftsLeaf p) (ctxOf w.vals t) 0 0 l r
    rw [ftsLeaf_sub] at hh
    have hc := (Unsent4.tag (PkACD.node_inside d)).symm.trans
      ((congrArg queryTag (e.trans hh)).trans (Unsent4.msg_tag ..))
    exact absurd hc (by decide)
  have hs : All FShape t.shape K 0 := fshape _ _ _ _
  change evalWithAnswerFn h (fullU c _ t.shape K) = some pair at he
  cases et : t.shape with
  | tip => rw [et] at hs; exact absurd hs.2 (by omega)
  | join b n l r =>
    rw [et] at hs he ht eq
    obtain ⟨L,R,hl,hr,_,_,mem⟩ := full _ _ _ he
    have hlog (q) (hq : q ∈ below h c K L R) : recorded w p q := by
      intro ha
      rw [eq]; exact (mem _ ha).mpr hq
    have hu : 2^(K-(K-1)) = 2 := by rw [show K-(K-1) = 1 by omega]; rfl
    rcases List.mem_append.mp ((mem _ hh).mp ht) with ha | ha
    · exact children_log (below_ctx ..) hd hz _ _ 0 _ (by omega) (by rw [hu];decide) hs.2.1 hl ha
        (fun _ h => hlog _ (List.mem_append_left _ h))
    · exact children_log (below_ctx ..) hd hz _ _ 1 _ (by omega) (by rw [hu];decide) hs.2.2 hr ha
        (fun _ h => hlog _ (List.mem_append_right _ h))
end
end ShrincsGolfCandidate.S2769.Red.PkF.Menu
