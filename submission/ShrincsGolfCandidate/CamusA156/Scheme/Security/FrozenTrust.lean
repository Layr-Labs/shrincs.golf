-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferTailRates
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FrozenHT
import ShrincsGolfCandidate.CamusA156.Scheme.Security.StoppedPrefix
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Security.SupplyCursor
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
section
namespace A156.Frozen.Trust
open A156.Flow A156.Window
def Entries {A : Type} (P : A→ Prop) (xs : List A) := ∀ x ∈ xs,P x
theorem Entries.push {A : Type} {P : A→ Prop} {xs : List A} {x : A}
    (all : Entries P xs) (ok : P x) : Entries P (xs ++ [x]) :=
  List.forall_mem_append.mpr ⟨all,fun _ m ↦ (List.mem_singleton.mp m).symm ▸ ok⟩
def Match (b : Nat) (L R : VT→ Prop) (p : Pick) :=
 L p.1∧R p.2∧agree b p.1.val p.2.val=true
structure Queue (P Q : St→ Prop) (L R : VT→ Prop) (b : Nat) (q : Half) : Prop where
 left : P q.l
 right : Q q.r
 xs : Entries L q.xs
 ys : Entries R q.ys
 pending : Entries (Match b L R) q.q
variable {P Q : St→ Prop} {L R : VT→ Prop} {b : Nat} {q : Half}
theorem Queue.leftAdd (v : Queue P Q L R b q) {x : VT} {s : St} (ok : L x) (next : P s) :
    Queue P Q L R b {q with l:=s,xs:=q.xs ++ [x],q:=(q.ys.filter fun y ↦ agree b x.val y.val).map fun y ↦ (x,y)}:=by
  refine ⟨next,v.right,v.xs.push ok,v.ys,?_⟩
  intro z mem
  obtain ⟨y,m,rfl⟩:=List.mem_map.mp mem
  obtain ⟨inside,eq⟩:=List.mem_filter.mp m
  exact ⟨ok,v.ys _ inside,eq⟩
theorem Queue.rightAdd (v : Queue P Q L R b q) {y : VT} {s : St} (ok : R y) (next : Q s) :
    Queue P Q L R b {q with r:=s,ys:=q.ys ++ [y],q:=(q.xs.filter fun x ↦ agree b x.val y.val).map fun x ↦ (x,y)}:=by
  refine ⟨v.left,next,v.xs,v.ys.push ok,?_⟩
  intro z mem
  obtain ⟨x,m,rfl⟩:=List.mem_map.mp mem
  obtain ⟨inside,eq⟩:=List.mem_filter.mp m
  exact ⟨v.xs _ inside,ok,eq⟩
theorem Queue.drop (v : Queue P Q L R b q) {x : Pick} {xs : List Pick} (e : q.q=x::xs) :
    Match b L R x∧Queue P Q L R b {q with q:=xs}:=by
  have valid:=v.pending
  rw [e] at valid
  obtain ⟨hd,tl⟩:=List.forall_mem_cons.mp valid
  exact ⟨hd,v.left,v.right,v.xs,v.ys,tl⟩
variable (h : World)
def Step (P : St→ Prop) (L : VT→ Prop) (f : St→ CoreJob (Option VT × St)) :=
 ∀ s, P s → let v := eval h (f s)
            P v.2 ∧ ∀ x,v.1=some x→ L x
theorem fill {a d : St→ CoreJob (Option VT × St)} (la : Step h P L a) (rd : Step h Q R d)
    (fuel : Nat) (v : Queue P Q L R b q) :
    Queue P Q L R b (eval h (fillM b a d fuel q)).2:=by
  induction fuel generalizing q with
  | zero=>exact v
  | succ n ih =>
    rw [fillM]
    split
    · exact v
    split
    · rw [eval_bind]
      have ok:=la _ v.left
      cases e : eval h (a q.l) with
      | mk head tail =>
        rw [e] at ok
        cases head with
        | none=>exact ⟨ok.1,v.right,v.xs,v.ys,v.pending⟩
        | some x=>exact ih (v.leftAdd (ok.2 x rfl) ok.1)
    · rw [eval_bind]
      have ok:=rd _ v.right
      cases e : eval h (d q.r) with
      | mk head tail =>
        rw [e] at ok
        cases head with
        | none=>exact ⟨v.left,ok.1,v.xs,v.ys,v.pending⟩
        | some x=>exact ih (v.rightAdd (ok.2 x rfl) ok.1)
variable (c : Ctx)
def lowVal (k i n : Nat):=eval h (c.ask k i n (c.lv k i).1 (c.lv k i).2)
def hashed (k i : Nat) (u : Pair):=eval h (c.ask k i 0 u.1 u.2)
def cached (k i : Nat) (m : OfferFresh.Cache) :=
 ∀ u v,(u,v) ∈ m→ v=hashed h c k i u
def state : Tr→ Nat→ Nat→ St→ Prop
 | .tip _r,k,i,.tip xs=>xs=(List.range xs.length).map (lowVal h c k i)
 | .join b _n l r,k,i,.join seen a d xs ys ps =>
  cached h c k i seen ∧
  Queue (state l (k-1) (2*i)) (state r (k-1) (2*i+1))
   (ValidVT h c l (k-1) (2*i)) (ValidVT h c r (k-1) (2*i+1)) b ⟨a,d,xs,ys,ps⟩
 | _,_,_,_=>False
abbrev HalfOk (b : Nat) (l r : Tr) (k i : Nat) :=
 Queue (state h c l (k-1) (2*i)) (state h c r (k-1) (2*i+1))
  (ValidVT h c l (k-1) (2*i)) (ValidVT h c r (k-1) (2*i+1)) b
theorem initial (t : Tr) (k i : Nat) : state h c t k i (St.init t):=by
 induction t generalizing k i with
 | tip=>rfl
 | join b n l r il ir =>
  refine ⟨?_,il _ _,ir _ _,?_,?_,?_⟩ <;> simp [Entries,cached]
theorem beginHalf (b : Nat) (l r : Tr) (k i : Nat) :
  HalfOk h c b l r k i ⟨St.init l,St.init r,[],[],[]⟩ :=
 by refine ⟨initial ..,initial ..,?_,?_,?_⟩ <;> simp [Entries]
theorem remember (k i : Nat) (p : Pair) {m : OfferFresh.Cache} (a : cached h c k i m) :
    cached h c k i (m ++ [(p,hashed h c k i p)]):=by
  intro u v hv
  rcases List.mem_append.mp hv with old|added
  · exact a _ _ old
  · cases List.mem_singleton.mp added
    rfl
theorem next_step (t : Tr) (k i : Nat) :
   Step h (state h c t k i) (ValidVT h c t k i) (nextM c t k i):=by
 induction t generalizing k i with
 | tip r =>
   intro s valid
   cases s with
   | join=>contradiction
   | tip seen =>
     change seen=(List.range seen.length).map (lowVal h c k i) at valid
     rw [nextM]
     split
     · rename_i below
       rw [eval_bind,eval_pure]
       constructor
       · change seen ++ [lowVal h c k i seen.length] =
           (List.range (seen ++ [_]).length).map (lowVal h c k i)
         rw [List.length_append,List.length_singleton,List.range_succ,List.map_append,
           List.map_singleton,← valid]
       · intro x eq
         dsimp only at eq
         split at eq
         · contradiction
         · cases eq
           exact .low below rfl
     · exact ⟨valid,fun _ e ↦ by contradiction⟩
 | join b n l r il ir =>
   intro s valid
   cases s with
   | tip=>contradiction
   | join seen a d xs ys ps =>
     rw [state] at valid
     rw [nextM]
     split
     · have done:=fill h (il (k-1) (2*i)) (ir (k-1) (2*i+1)) (l.cap+r.cap) valid.2
       rw [eval_bind]
       split
       rename_i flag q eq
       rw [eq] at done
       change HalfOk h c b l r k i q at done
       split
       · rename_i p rest _ e
         rw [eval_bind,eval_pure]
         obtain ⟨good,after⟩:=done.drop e
         refine ⟨⟨remember h c k i _ valid.1,after⟩,?_⟩
         intro x out
         dsimp only at out
         split at out
         · contradiction
         · cases out
           exact .up good.1 good.2.1 good.2.2 rfl
       · exact ⟨⟨valid.1,done⟩,fun _ e ↦ by contradiction⟩
     · exact ⟨valid,fun _ e ↦ by contradiction⟩
theorem next_fill (b : Nat) (l r : Tr) (k i fuel : Nat) {q : Half} (ok : HalfOk h c b l r k i q) :
    HalfOk h c b l r k i (eval h (fillM b (nextM c l (k-1) (2*i))
      (nextM c r (k-1) (2*i+1)) fuel q)).2 :=
  fill h (next_step h c l _ _) (next_step h c r _ _) fuel ok
end A156.Frozen.Trust
end
section
namespace A156.Frozen.Trust
open A156.Flow A156.Window
theorem paired {L R : VT→ Prop} {xs ys : List VT} (b : Nat)
    (left : Entries L xs) (right : Entries R ys) :
    Entries (Match b L R) (pairs b xs ys):=by
  intro p mem
  obtain ⟨x,hx,other⟩:=List.mem_flatMap.mp mem
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp other
  obtain ⟨inside,eq⟩:=List.mem_filter.mp hy
  exact ⟨left _ hx,right _ inside,eq⟩
variable (h : World) (c : Ctx)
theorem eval_forL {A B : Type} (f : A→ CoreJob B) (xs : List A) :
    eval h (forL f xs)=xs.map (fun x ↦ eval h (f x)):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    rw [forL,eval_bind,eval_bind,eval_pure,ih,List.map_cons]
theorem concatenate (f : Nat→ Node) (xs : Nodes) (r n : Nat)
   (good : xs=(List.range xs.length).map f) (lt : n < r) :
   (xs ++ ((List.range r).drop xs.length).map f).getD n 0=f n:=by
 rw [List.getD_eq_getElem?_getD]
 by_cases test : n < xs.length
 · rw [List.getElem?_append_left test]
   conv=>lhs; arg 1; rw [good]
   rw [List.getElem?_map,List.getElem?_range test]
   rfl
 · rw [List.getElem?_append_right (Nat.le_of_not_gt test),List.getElem?_map,
     List.getElem?_drop,Nat.add_sub_of_le (Nat.le_of_not_gt test),List.getElem?_range lt]
   rfl
theorem add_cache (k i : Nat) (us : List Pair) (m : OfferFresh.Cache)
   (ok : cached h c k i m) : cached h c k i (eval h (addM c k i us m)):=by
 induction us generalizing m with
 | nil=>exact ok
 | cons p ps ih =>
   rw [addM]
   split
   · exact ih m ok
   · rw [eval_bind]
     exact ih _ (remember h c k i p ok)
theorem batch (t : Tr) (k i : Nat) (s : St) (v : state h c t k i s) :
  Entries (ValidVT h c t k i) (eval h (batchM c t k i s)).2:=by
 induction t generalizing k i s with
 | tip r =>
  cases s with
  | join=>contradiction
  | tip seen =>
   rw [batchM,eval_bind,eval_pure,eval_forL]
   intro y mem
   obtain ⟨n,hn,rfl⟩:=List.mem_map.mp (List.mem_filter.mp mem).1
   have hn' := List.mem_range.mp hn
   exact .low hn' (concatenate _ seen r n v hn')
 | join b cap l r il ir =>
  cases s with
  | tip=>contradiction
  | join m a d xs ys ps =>
   rw [state] at v
   rw [batchM,eval_bind,eval_bind,eval_bind,eval_pure]
   have ok:=paired b (il (k-1) (2*i) a v.2.left) (ir (k-1) (2*i+1) d v.2.right)
   intro y mem
   obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_filter.mp mem).1
   have valid:=ok p (List.mem_of_mem_take hp)
   refine ValidVT.up valid.1 valid.2.1 valid.2.2 ?_
   refine add_cache h c k i _ _ v.1 _ _ (OfferFresh.read _ _ (OfferFresh.added h c k i _ _ m ?_))
   exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
theorem batch_pairs (b n : Nat) (l r : Tr) (k : Nat) {s : Half}
    (ok : HalfOk h c b l r k 0 s) :
    Entries (ValidPick h c (.join b n l r) k 0)
      (pairs b (eval h (batchM c l (k-1) 0 s.l)).2 (eval h (batchM c r (k-1) 1 s.r)).2) :=
  paired b (batch h c l _ _ _ ok.left) (batch h c r _ _ _ ok.right)
theorem search (t : Tr) (k : Nat) (p : Pick)
   (got : eval h (searchM c t k)=some p) : ValidPick h c t k 0 p:=by
 cases t with
 | tip=>contradiction
 | join b n l r =>
   have valid:=next_fill h c b l r k 0 (l.cap+r.cap) (beginHalf h c b l r k 0)
   rw [searchM,eval_bind] at got
   split at got
   rename_i flag u eq
   rw [eq] at valid
   change HalfOk h c b l r k 0 u at valid
   split at got
   · rename_i x xs peek
     rw [eval_pure,Option.some.injEq] at got
     subst x
     exact (valid.drop peek).1
   · rw [eval_bind,eval_bind,eval_pure] at got
     exact batch_pairs h c b n l r k valid p (List.mem_of_mem_head? got)
theorem top (rs : Nodes) (pick : Pick) (got : eval h (topMatch rs)=some pick) :
  ValidPick h (treeCtx 3 0 rs) (htShape 3) (ht 3) 0 pick :=
 search h _ _ _ _ got
end A156.Frozen.Trust
end
section
namespace A156.Frozen.Trust
open A156.Flow A156.Window A156.Sampling A156.Trace
inductive CursorOk (h : World) (c : Ctx) : Tr→ Nat→ Cursor→ Prop where
 | pending {b n k : Nat} {l r : Tr} {q : Half}
     (valid : HalfOk h c b l r k 0 q) :
     CursorOk h c (.join b n l r) k (.lazy c b n l r k q)
 | queued {t : Tr} {k : Nat} {ps : List Pick} (valid : Entries (ValidPick h c t k 0) ps) :
     CursorOk h c t k (.batch ps)
def StepOk (h : World) (c : Ctx) (t : Tr) (k : Nat) (v : Option (Cursor × Pick)) :=
 ∀ a p,v=some (a,p)→ CursorOk h c t k a∧ValidPick h c t k 0 p
variable {h : World} {c : Ctx} {t : Tr} {k : Nat}
theorem init_ok (h : World) (c : Ctx) (t : Tr) (k : Nat) :
  CursorOk h c t k (startCursor c k t):=by
 cases t with
 | tip=>exact .queued (by simp [Entries])
 | join=>exact .pending (beginHalf ..)
theorem queue_ok {ps : List Pick} (ok : Entries (ValidPick h c t k 0) ps) :
    StepOk h c t k (fromList ps):=by
  intro a p somePair
  cases ps with
  | nil=>contradiction
  | cons head tail =>
    obtain ⟨headOk,tailOk⟩:=List.forall_mem_cons.mp ok
    cases somePair
    exact ⟨.queued tailOk,headOk⟩
theorem step_ok {a : Cursor} (ok : CursorOk h c t k a) :
    StepOk h c t k (eval h (advance a)):=by
  cases ok with
  | queued valid=>exact queue_ok valid
  | @pending b n k l r q good =>
    have ready:=next_fill h c b l r k 0 (l.cap+r.cap) good
    rw [advance,eval_bind]
    split
    rename_i flag u eq
    rw [eq] at ready
    change HalfOk h c b l r k 0 u at ready
    split
    · rename_i p ps hd
      obtain ⟨yes,rest⟩:=ready.drop hd
      intro a v found
      rw [eval_pure] at found
      cases found
      exact ⟨.pending rest,yes⟩
    · split
      · rw [eval_bind,eval_bind,eval_pure]
        apply queue_ok
        intro p mem
        exact batch_pairs _ _ _ n _ _ _ ready p (List.mem_filter.mp (List.mem_of_mem_take mem)).1
      · intro a v found
        contradiction
theorem from_advance {a a' : Cursor} {p : Pick}
    (ok : CursorOk h c t k a) (found : eval h (advance a)=some (a',p)) :
    CursorOk h c t k a' ∧ ValidPick h c t k 0 p :=
  step_ok ok _ _ found
end A156.Frozen.Trust
end
section
namespace A156.Frozen.Trust
open A156.Flow A156.Window A156.Sampling A156.Trace
attribute [local irreducible] advance launch pull judge pause save
variable {h : World} {k : Key} {p : Position} {l : Layer} {nd : Node}
    {n j : Nat} {x y : Material} {q : Pair} {b : Basis} {c : Ctx} {height : Nat} {shape : Tr}
def StoredPick (h : World) (p : Position) (l : Layer) (nd : Node)
  (b : Basis) (c : Ctx) (height : Nat) (shape : Tr) (x y : Material) (q : Pair) :=
 ∃ pick,ValidPick h c shape height 0 pick∧q=nodes pick ∧
  judge l nd (h (wotsKey p l q)) = .take ∧ ∀ r,
   save y r=⟨x.pending,default,none,default,x.saved ++ [⟨b,pick,r⟩]⟩
theorem continuation {a : Cursor}
    (win : (play h (Flow.search (fun u ↦ (pull k p l u).run) p l nd n j x)).2=some (y,q))
    (beginAt : eval h (launch k p l x)=(b,a))
    (valid : CursorOk h c shape height a) :
    StoredPick h p l nd b c height shape x y q:=by
  induction n generalizing j x a with
  | zero=>contradiction
  | succ n ih =>
    rw [Flow.search,link_result,step,beginAt] at win
    cases e : eval h (advance a) with
    | none =>
      simp only [e,Option.map_none,done_result] at win
      contradiction
    | some v =>
      obtain ⟨a',choice⟩:=v
      obtain ⟨va,vc⟩:=from_advance valid e
      simp only [e,Option.map_some,ask_result] at win
      split at win
      · rename_i yes
        rw [done_result,Option.some.injEq,Prod.mk.injEq] at win
        obtain ⟨rfl,rfl⟩:=win
        refine ⟨choice,vc,rfl,yes,?_⟩
        intro r
        rw [save,pause]
        rfl
      · split at win
        · contradiction
        · rename_i j' rest
          have later := ih win (paused h k p l x b a' choice) va
          unfold StoredPick at later ⊢
          rw [pause] at later
          exact later
theorem selected
  (win : (play h (Flow.search (fun u ↦ (pull k p l u).run) p l nd n j x)).2=some (y,q))
  (launch_eq : eval h (launch k p l x)=(b,startCursor c height shape)) :
  ∃ pick,ValidPick h c shape height 0 pick∧q=nodes pick ∧
  judge l nd (h (wotsKey p l q)) = .take ∧ ∀ r,
   save y r=⟨x.pending,default,none,default,x.saved ++ [⟨b,pick,r⟩]⟩ :=
 continuation win launch_eq (init_ok h c shape height)
end A156.Frozen.Trust
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Paid
open A156.Codec (CodecValue)
variable (h : World) (k : Key) (p : Position) (l : Layer)
def bank:=eval h (canon k l (treeAt p l))
def preRow:=eval h (sibling k l (treeAt p l) (leafAt p l))
def cached:=eval h (rows k l (treeAt p l) (preRow h k p l))
def atRow:=row h p l (coefficient h k l (treeAt p l) (leafAt p l))
def side:=neighbor l.val (leafAt p l) (bank h k p l)
def tableTop (w : Pick):=projectTop (eval h (canon k 3 0)) w
def ticket (a : Pick):=h (wotsKey p l (nodes a))
def number (a : Pick):=rank l (ticket h p l a)
def basisFor :=
 if l=0 then Basis.fts (eval h (forest k p)) else .lower (cached h k p (lower l))
def contextFor :=
 if l=0 then ownerCtx (positionWord p) (ownerPairs (eval h (forest k p)))
 else treeCtx (lower l).val (treeAt p (lower l)) (bank h k p (lower l))
def shapeFor :=
 if l=0 then ownerShape (ownerLog p) else htShape (lower l).val
def heightFor :=
 if l=0 then ownerLog p else ht (lower l).val
def accepted (a : Pick) :=
 ValidPick h (contextFor h k p l) (shapeFor p l) (heightFor p l) 0 a ∧
  judge l (side h k p l) (ticket h p l a) = .take
def saved (a : Pick) : Selected:=⟨basisFor h k p l,a,number h p l a⟩
def storage (x : Material) (a : Pick) : Material :=
 ⟨(readyAt h k p l x).pending,default,none,default,x.saved ++ [saved h k p l a]⟩
attribute [local irreducible] rows canon fullLeaf forest treeCtx ownerCtx startCursor
theorem cached_map : (cached h k p l).map Row.node=bank h k p l :=
 rows_eq h k l _ _ (prepared h k l _ _)
theorem cached_at : (cached h k p l).getD (leafAt p l) default=atRow h k p l :=
 active_row h k p l
theorem bank_at : (bank h k p l).getD (leafAt p l) 0=(atRow h k p l).node :=
 canonical_at h k l _ _ (lf_lt p l)
theorem side_at (w : Pick) :
   siblingAt h k (tableTop h k w) l (treeAt p l) (leafAt p l)=side h k p l:=by
 rw [siblingAt]
 split
 · rename_i e
   subst l
   change neighbor 3 (p.f3.val % 412) _=neighbor 3 p.f3.val _
   rw [Nat.mod_eq_of_lt p.f3.isLt]
   rfl
 exact (first_eq h k p l).symm
def posed (x : Material) :=
 x.paused=none∧(l ≠ 0→ x.prior=preRow h k p (lower l))
theorem start_at {x : Material} (ready : posed h k p l x) :
    eval h (launch k p l (readyAt h k p l x)) =
     (basisFor h k p l,startCursor (contextFor h k p l) (heightFor p l) (shapeFor p l)):=by
  have hold : (readyAt h k p l x).paused=none∧(readyAt h k p l x).prior=x.prior:=by
    unfold readyAt
    split <;> exact ⟨ready.1,rfl⟩
  rw [launch,hold.1]
  by_cases z : l=0
  · simp only [basisFor,contextFor,heightFor,shapeFor,z,if_true,eval_bind,eval_pure]
    rfl
  simp only [basisFor,contextFor,heightFor,shapeFor,z,if_false,hold.2,ready.2 z,eval_bind,eval_pure]
  change (Basis.lower (cached h k p (lower l)),
    treeCursor (lower l) (treeAt p (lower l)) ((cached h k p (lower l)).map Row.node))=_
  rw [cached_map]
  rfl
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Paid
open A156.Codec (CodecValue)
variable {h : World} {k : Key} {d : Draw} {l : Layer} {x : Material} {w : Pick}
  {render : Renderer} {v : CodecValue}
attribute [local irreducible] tableTop basisFor side judge pull search
 save Flow.rank prepare startCursor
theorem stage_use {next : Material→ Job (Nat ⊕ CodecValue)}
    (ready : posed h k d.pos l x)
    (win : (play h (stage (signer render) k (tableTop h k w) d l x next)).2 = .inr v) :
    ∃ a,accepted h k d.pos l a ∧
      (play h (next (storage h k d.pos l x a))).2 = .inr v:=by
  let p:=d.pos
  let t:=tableTop h k w
  let stocked:=readyAt h k p l x
  let nd:=side h k p l
  unfold stage at win
  rw [link_result] at win
  have first : (play h (if l=3 then Plan.done (x,t.first p.f3)
      else (signer render).prepare k t d l x)).2=(stocked,nd):=by
    change (play h (beginStage k p l t x)).2=_
    rw [Frozen.initial,side_at h k p l w]
  rw [first,link_result] at win
  cases eq : (play h (Flow.search (fun u=>(pull k d.pos l u).run)
      d.pos l nd (limit l) 13 stocked)).2 with
  | none =>
    simp only [signer,eq,done_result] at win
    contradiction
  | some ans =>
    obtain ⟨y,q⟩:=ans
    obtain ⟨a,ok,rfl,yes,stored⟩:=Trust.selected eq (start_at h k p l ready)
    simp only [signer,eq,ask_result,stored] at win
    have preserved : stocked.saved=x.saved:=by unfold stocked readyAt; split <;> rfl
    rw [preserved] at win
    exact ⟨a,⟨ok,yes⟩,win⟩
theorem further {l' : Layer} {a : Pick} (lt : l≠3) (e : lower l'=l) :
    posed h k d.pos l' (storage h k d.pos l x a) := by
  refine ⟨rfl,fun _ => ?_⟩
  simp only [storage,readyAt,if_neg lt,e,preRow]
def record (h : World) (k : Key) (d : Draw) (a b c e : Pick) : List Selected :=
 [saved h k d.pos 0 a,saved h k d.pos 1 b,saved h k d.pos 2 c,saved h k d.pos 3 e]
def outgoing (h : World) (k : Key) (d : Draw) (w a b c e : Pick) :=
 complete w d (body d (tableTop h k w) (record h k d a b c e)
  (eval h (upper k d.pos.f3.val)))
attribute [local irreducible] Frozen.finish Wire.value upper body complete
theorem rendering (r : Salt) (endState : Material)
   (win : (play h ((signer (renderWith Wire.pack w)).finish k (tableTop h k w) r d endState)).2.val=v) :
   v=Wire.value r d (complete w d (body d (tableTop h k w) endState.saved
        (eval h (upper k d.pos.f3.val)))):=by
 refine win.symm.trans ?_
 unfold signer
 change (eval h (Frozen.finish (renderWith Wire.pack w) k (tableTop h k w) r d endState)).val=_
 rw [Frozen.finish,eval_bind,eval_pure]
 rfl
attribute [local irreducible] Wire.pack
theorem selections (r : Salt) (rs : Nodes)
  (win : (play h (attempt (signer (renderWith Wire.pack w)) k rs (tableTop h k w) r d)).2 =
   .inr v) :
  ∃ a b c e,accepted h k d.pos 0 a∧accepted h k d.pos 1 b ∧
   accepted h k d.pos 2 c∧accepted h k d.pos 3 e ∧
    v=Wire.value r d (outgoing h k d w a b c e):=by
 unfold attempt at win
 obtain ⟨a,ha,win⟩:=stage_use ⟨rfl,fun q=>False.elim (q rfl)⟩ win
 obtain ⟨b,hb,win⟩:=stage_use (further (by decide) rfl) win
 obtain ⟨c,hc,win⟩:=stage_use (further (by decide) rfl) win
 obtain ⟨e,he,win⟩:=stage_use (further (by decide) rfl) win
 rw [link_result,done_result,Sum.inr.injEq] at win
 have rendered:=rendering r _ win
 simp only [storage,signer,blank,List.nil_append,List.cons_append] at rendered
 exact ⟨a,b,c,e,ha,hb,hc,he,rendered⟩
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Paid
open A156.Codec (CodecValue)
def fullOpen (h : World) (k : Key) (p : Position) (l : Layer) (a b : Pick) : Opening :=
 ⟨wotsChains l (number h p l a) (atRow h k p l),
  side h k p l :: (opening p l b).1,(opening p l b).2⟩
structure Certificate (h : World) (k : Key) (p : Position) (o : Openings)
  (l : Layer) (a b : Pick) : Prop where
 judged : judge l (side h k p l) (ticket h p l a) = .take
 valid : ValidPick h (treeCtx l.val (treeAt p l) (bank h k p l)) (htShape l.val) (ht l.val) 0 b
 field : Wire.rowAt o l=fullOpen h k p l a b
variable {h : World} {k : Key} {p : Position} {d : Draw} {l : Layer} {a b : Pick}
  {o : Openings}
attribute [local irreducible] wotsChains atRow judge bank side opening Wire.rowAt Wire.value
theorem Certificate.right (ok : Certificate h k p o l a b) :
  RightPick h p l (atRow h k p l).node (side h k p l) b:=by
 have valid:=valid_path (p:=p) (l:=l) ok.valid
 rw [bank_at] at valid
 unfold HT.side
 exact valid
theorem Certificate.length (ok : Certificate h k p o l a b) :
  (Wire.rowAt o l).siblings.length=pathLen p l:=by
 have len:=ok.right.bounds.1
 have:=(path_bounds p l).1
 rw [ok.field,fullOpen,List.length_cons,len]
 omega
theorem Certificate.side (ok : Certificate h k p o l a b) :
  Wire.first o l=HT.side h k p l:=by rw [Wire.first,ok.field]; rfl
theorem last_prepend (x : Node) (ys : Nodes) (ne : ys ≠ []) :
  (x :: ys).getLastD 0=ys.getLastD 0:=by cases ys <;> first | contradiction | rfl
theorem Certificate.last (ok : Certificate h k p o 3 a b) :
  Wire.last o=(opening p 3 b).1.getLastD 0∧(Wire.last o).toNat < 156*2^120:=by
 obtain ⟨len,_,small⟩:=ok.right.bounds
 have:=(path_bounds p 3).1
 have ne : (opening p 3 b).1 ≠ []:=by
  intro e
  rw [e,List.length_nil] at len
  omega
 have out : Wire.last o=(opening p 3 b).1.getLastD 0:=by
  rw [Wire.last,ok.field,fullOpen]
  exact last_prepend _ _ ne
 refine ⟨out,?_⟩
 rw [out,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,←List.getD_eq_getElem?_getD]
 exact small _ (by omega)
theorem Certificate.filled (ok : Certificate h k d.pos o l a b) (r : Salt)
   (paths : Wire.PathShape d.pos o) :
   loaded d.pos l (Wire.value r d o) b ((Wire.last o).toNat/2^19):=by
 obtain ⟨_,nonceBound,small⟩:=ok.right.bounds
 refine ⟨?_,?_,?_⟩
 · rw [Wire.layer_nonce _ _ _ l (by rw [ok.field]; exact nonceBound),ok.field]
   rfl
 · intro j hj cur agreeAt
   have bound : j < pathLen d.pos l - 1:=by unfold width at hj; omega
   have read:=Wire.read_layer r d paths l hj cur
   simp only [ok.field,fullOpen,List.getD_cons_succ] at read
   exact read (small j bound) agreeAt
 · intro e
   subst l
   rw [ok.last.1]
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Paid
variable {h : World} {k : Key} {d : Draw} {l : Layer} {a b : Pick} {o : Openings}
attribute [local irreducible] Wire.rowAt Wire.value validLayer unrank wotsChains leaf path
  Fts.chainAt wotsKey fullLeaf
theorem Certificate.chain (ok : Certificate h k d.pos o l a b) (r : Salt)
   (shape : Wire.ChainShape o) :
   (play h (leaf d.pos (Wire.value r d o) l (unrank l (number h d.pos l a)))).2 =
     (atRow h k d.pos l).node:=by
 unfold atRow
 apply issued_leaf
 · exact Nat.mod_lt _ (wots_limits l).1
 intro j hj
 have read:=Wire.read_layer_chain r d shape l hj
 simp only [ok.field,fullOpen,atRow] at read
 exact read (points_small h d.pos l _ _ _ hj)
theorem Certificate.granted (ok : Certificate h k d.pos o l a b) (r : Salt) :
  validLayer (Wire.value r d o) l (ticket h d.pos l a) ∧
  BitVec.ofNat 129 (joinAt (Wire.value r d o) (layerSlot l) (grant l (ticket h d.pos l a))) =
   HT.side h k d.pos l:=by
 have read:=Wire.joined_layer r d o l (ticket h d.pos l a)
 rw [ok.side] at read
 exact read (first_small h k d.pos l) ok.judged
theorem Certificate.step (ok : Certificate h k d.pos o l a b) (r : Salt)
  (ch : Wire.ChainShape o) (pa : Wire.PathShape d.pos o) (next : Pair→ Job Bool) :
  (play h (layer verifier (Wire.value r d o) d.pos ((Wire.last o).toNat/2^19) l (nodes a) next)).2 =
   (play h (next (nodes b))).2:=by
 obtain ⟨yes,first⟩:=ok.granted r
 have active:=ok.chain r ch
 unfold number ticket at active
 unfold ticket at yes first
 rw [layer,ask_result,if_pos yes,link_result,first,verifier_callbacks.2,
  recover,link_result,active,ok.right.replay _ _ (ok.filled r pa)]
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Paid
variable {h : World} {k : Key} {d : Draw} {l u : Layer} {a b : Pick} {o : Openings}
attribute [local irreducible] row atRow wotsChains cached bank preRow rows canon eval
 ownerOpening openPair number ticket
theorem lower_field {p : Position} (step : lower u=l) (nonzero : u ≠ 0) :
    lowerOpening p l (saved h k p l a).rank (saved h k p u b)=fullOpen h k p l a b:=by
  simp only [lowerOpening,saved,basisFor,if_neg nonzero,step,cached_map,cached_at]
  rfl
theorem lower_certificate {p : Position} (here : accepted h k p l a) (later : accepted h k p u b)
    (step : lower u=l) (nonzero : u ≠ 0)
    (found : Wire.rowAt o l=lowerOpening p l (saved h k p l a).rank (saved h k p u b)) :
    Certificate h k p o l a b:=by
  refine ⟨here.2,?_,found.trans (lower_field step nonzero)⟩
  have ok:=later.1
  simp only [contextFor,heightFor,shapeFor,if_neg nonzero,step] at ok
  exact ok
theorem accepted.owner {p : Position} (who : accepted h k p 0 a) :
    ValidPick h (ownerCtx (positionWord p) (ownerPairs (eval h (forest k p))))
      (ownerShape (ownerLog p)) (ownerLog p) 0 a:=by
  have ok:=who.1
  simp only [contextFor,heightFor,shapeFor,if_true] at ok
  exact ok
theorem accepted.length {p : Position} (who : accepted h k p 0 a)
    (whereAt : d.pos=p) :
    (ownerOpening d (saved h k d.pos 0 a)).siblings.length=Fts.uLog d.pos:=by
  subst p
  exact (Fts.owner_opening_bounds (d:=d) (x:=saved h k d.pos 0 a) who.owner).2.1
attribute [local irreducible] lowerOpening saved tableTop upper fullOpen Wire.rowAt
theorem top_field (w a b c e : Pick) :
   Wire.rowAt (outgoing h k d w a b c e) 3=fullOpen h k d.pos 3 e w:=by
 rw [outgoing,top_upper,fullOpen]
 unfold atRow
 simp only [Wire.rowAt,complete,body,record,List.cons_append,List.nil_append]
 simp only [show (3 : Layer).val = 3 by rfl,List.getD_cons_succ,List.getD_cons_zero,
   show treeAt d.pos 3=0 by rfl,show leafAt d.pos 3=d.pos.f3.val by rfl,
   side,opening,bank,tableTop,saved,projectTop]
def topGood (h : World) (k : Key) (w : Pick) :=
 ValidPick h (treeCtx 3 0 (eval h (canon k 3 0))) (htShape 3) (ht 3) 0 w
structure Legal (h : World) (k : Key) (d : Draw) (w a b c e : Pick) : Prop where
 valid : topGood h k w
 zero : accepted h k d.pos 0 a
 one : accepted h k d.pos 1 b
 two : accepted h k d.pos 2 c
 three : accepted h k d.pos 3 e
variable {w c e : Pick}
theorem Legal.certs (good : Legal h k d w a b c e) :
   let out:=outgoing h k d w a b c e
   Certificate h k d.pos out 0 a b∧Certificate h k d.pos out 1 b c ∧
   Certificate h k d.pos out 2 c e∧Certificate h k d.pos out 3 e w:=by
 refine ⟨lower_certificate good.zero good.one rfl (by decide) ?_,
         lower_certificate good.one good.two rfl (by decide) ?_,
         lower_certificate good.two good.three rfl (by decide) ?_,
         ⟨good.three.2,?_,top_field ..⟩⟩
 · unfold Wire.rowAt; rfl
 · unfold Wire.rowAt; rfl
 · unfold Wire.rowAt; rfl
 · unfold bank
   exact good.valid
theorem Legal.paths (good : Legal h k d w a b c e) :
   Wire.PathShape d.pos (outgoing h k d w a b c e):=by
 obtain ⟨c0,c1,c2,c3⟩:=good.certs
 refine ⟨good.zero.length rfl,?_⟩
 intro i
 rcases four_layers i with rfl|rfl|rfl|rfl
 · exact c0.length
 · exact c1.length
 · exact c2.length
 · exact c3.length
theorem Legal.chains (_good : Legal h k d w a b c e) :
  Wire.ChainShape (outgoing h k d w a b c e) :=
 Wire.real_chains ..
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Paid
variable {h : World} {k : Key} {d : Draw} {a b c e w : Pick}
attribute [local irreducible] upper eval Wire.value Wire.pack Flow.layer tableTop
 ownerOpening openPair number ticket Flow.validLayer validTop Fts.fts judge forest
theorem Legal.owner (good : Legal h k d w a b c e) (r : Salt) :
  (play h (verifier.fts d (Wire.value r d (outgoing h k d w a b c e)))).2=nodes a:=by
 rw [verifier_callbacks.1]
 exact (Fts.complete_body_fts_reconstruct h k r d w (tableTop h k w)
  (record h k d a b c e) (eval h (upper k d.pos.f3.val)) a rfl rfl good.zero.owner).1
theorem Legal.root (good : Legal h k d w a b c e) (r : Salt) :
  let out:=outgoing h k d w a b c e
  let pk:=pkOf (h (rootKey (nodes w)))
  (play h (Flow.paths verifier pk (Wire.value r d out) d ((Wire.last out).toNat/2^19))).2=true:=by
 obtain ⟨h0,h1,h2,h3⟩:=good.certs
 dsimp only
 rw [Flow.paths,link_result,good.owner r,
  h0.step r good.chains good.paths,h1.step r good.chains good.paths,
  h2.step r good.chains good.paths,h3.step r good.chains good.paths,
  ask_result,done_result,beq_self_eq_true]
theorem Legal.last (good : Legal h k d w a b c e) :
  let out:=outgoing h k d w a b c e
  Wire.last out=(tableTop h k w).last d.pos.f3 ∧
  (Wire.last out).toNat < 156*2^120:=by
 have top:=good.certs.2.2.2
 refine ⟨?_,top.last.2⟩
 rw [Wire.last,top.field,fullOpen]
 unfold tableTop
 rfl
theorem Legal.header {z : Answer} (good : Legal h k (readDraw z) w a b c e) (r : Salt)
    (hit : matchesTarget (tableTop h k w).target z) :
    let d:=readDraw z
    let out:=outgoing h k d w a b c e
    let v:=Wire.value r d out
    validTop v z∧joinAt v .top (carry z).val=(Wire.last out).toNat / 2^19:=by
  have bounds:=good.last
  have same : (carry z).val=(Wire.last (outgoing h k (readDraw z) w a b c e)).toNat /
      2^19 % Codec.carryRad .top:=by
    rw [hit.2,bounds.1]
    rfl
  have read:=Wire.joined_top r (readDraw z) _ z hit.1 bounds.2 same
  exact ⟨read.1,read.2.1⟩
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling A156.Trace A156.Paid
open A156.Codec (CodecValue)
attribute [local irreducible] retained topMatch canon generate signFull upper eval
 Wire.value Wire.pack Codec.encode Flow.attempt Frozen.finish readDraw
theorem witnesses (h : World) (p : Job Nodes) (f : Nodes→ CoreJob (Option Pick)) :
  (play h (witnessRows p (fun xs=>(f xs).run))).2 =
   ((play h p).2,eval h (f (play h p).2)):=by
 rw [witnessRows,link_result,link_result,done_result]
 unfold eval
 rfl
theorem retained_witness {h : World} {k : Key} {rs : Nodes} {w : Pick}
    (got : (play h (retained k)).2=(rs,some w)) :
    rs=eval h (canon k 3 0)∧topGood h k w:=by
  rw [retained,witnesses h _ topMatch,top_canon,Prod.mk.injEq] at got
  unfold topGood
  exact ⟨got.1.symm,Trust.top h _ w got.2⟩
theorem uses_root {h : World} {sk : Secret} {rs : Nodes} {w : Pick}
    (got : (play h (retained (seedOf sk))).2=(rs,some w)) :
    (play h (generate sk)).2=pkOf (h (rootKey (nodes w))):=by
  rw [generate,link_result,got,ask_result,done_result]
  rfl
theorem exposed (h : World) (sk : Secret) (m : Message) (sig : Signature)
  (win : (play h (signFull Wire.pack sk m)).2=some sig) :
  ∃ (w a b c e : Pick) (r : Salt) (z : Answer),
   let k:=seedOf sk
   let d:=readDraw z
   Legal h k d w a b c e∧z=h (hashMsg r m)∧matchesTarget (tableTop h k w).target z ∧
   (play h (generate sk)).2=pkOf (h (rootKey (nodes w))) ∧
   Codec.encode (Wire.value r d (outgoing h k d w a b c e))=sig:=by
 obtain ⟨rs,w,r,z,xs,got,_,eq,hit,won,_,enc,_⟩:=Wire.issued h sk m sig win
 obtain ⟨rfl',tree⟩:=retained_witness got
 subst rs
 have key:=uses_root got
 change matchesTarget (tableTop h (seedOf sk) w).target z at hit
 change (play h (attempt _ _ _ (tableTop h (seedOf sk) w) r (readDraw z))).2=_ at won
 obtain ⟨a,b,c,e,v0,v1,v2,v3,opened⟩:=selections (w:=w) r _ won
 exact ⟨w,a,b,c,e,r,z,⟨tree,v0,v1,v2,v3⟩,eq,hit,key,(congrArg Codec.encode opened.symm).trans enc⟩
end A156.Frozen.HT
end
section
namespace A156.Frozen
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
attribute [local irreducible] Wire.value Wire.pack retained generate signFull Codec.encode
 Codec.decode Codec.emit readDraw HT.outgoing HT.tableTop HT.ticket hashMsg pkOf
 validTop Flow.paths Flow.layer Fts.fts Wire.last rootKey
theorem checks (h : World) (k : Key) (m : Message) (r : Salt) (z : Answer)
  (w a b c e : Pick) (legal : HT.Legal h k (readDraw z) w a b c e)
  (eq : z=h (hashMsg r m)) (hit : matchesTarget (HT.tableTop h k w).target z) :
  let out:=HT.outgoing h k (readDraw z) w a b c e
  let pk:=pkOf (h (rootKey (nodes w)))
  (play h (check verifier pk m (some (Wire.value r (readDraw z) out)))).2=true:=by
 have salt (d : Draw) (o : Openings) : BitVec.ofFin (Wire.value r d o).salt=r:=by
  unfold Wire.value; rfl
 dsimp only
 obtain ⟨valid,same⟩:=legal.header r hit
 rw [check,ask_result,salt,←eq,if_pos valid,same]
 exact legal.root r
theorem honest_verify (h : World) (sk : Secret) (m : Message) (sig : Signature)
  (win : (play h (signFull Wire.pack sk m)).2=some sig) :
  (play h (verify verifier (play h (generate sk)).2 m sig)).2=true:=by
 obtain ⟨w,a,b,c,e,r,z,legal,eq,hit,key,enc⟩:=HT.exposed h sk m sig win
 rw [key,←enc,verify,Codec.decode_encode]
 exact checks h (seedOf sk) m r z w a b c e legal eq hit
end A156.Frozen
end
section
noncomputable section
namespace A156.Auth
open A156.Trace A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Frozen A156.Frozen.HT
open A156.Codec (CodecValue)
open scoped Classical
attribute [local irreducible] generate signFull Wire.pack verifier retained play
 verify validTop joined Flow.layer Flow.paths Wire.value HT.leaf
variable (h : World) (p : Position) (l : Layer) (v : CodecValue) (x y : Node)
def tipQ (p : Position) (l : Layer) (x y : Node) (n : Nat) : Query :=
 branch p l (initial p l) (startHeight p l) n (Fts.orient (index p l) x y)
def nodeQ (p : Position) (l : Layer) (j : Nat) (z : Pair) : Query :=
 branch p l (loc p l j/2) (level p l j) 0 z
def current (j : Nat):=follow h p v l x y (nonce v l) j
def sib (j : Nat):=Fts.sibAt p v (laySlot p l+j) (current h p l v x y j)
def call : Nat→ Query
 | 0=>tipQ p l x y (nonce v l)
 | j+1=>nodeQ p l j
   (Fts.orient (loc p l j) (current h p l v x y j) (sib h p l v x y j))
def requests {X : Type} (h : World) (f : Job X):=(play h f).1.map Prod.fst
theorem ascent_add (m n j k i : Nat) (z : Node) :
   requests h (climb p v l (m+n) j k i z) =
     requests h (climb p v l m j k i z) ++
     requests h (climb p v l n (j+m) (k+m) (i/2^m)
       (play h (climb p v l m j k i z)).2):=by
 induction m generalizing j k i z with
 | zero =>
   rw [Nat.zero_add,Nat.add_zero,Nat.add_zero,Nat.pow_zero,Nat.div_one,climb,done_result]
   have empty : requests h (.done z)=[]:=by rw [requests,play]; rfl
   rw [empty,List.nil_append]
 | succ m ih =>
   rw [Nat.succ_add]
   conv=>lhs; arg 2; rw [climb]
   conv=>rhs; lhs; arg 2; rw [climb]
   conv=>rhs; rhs; arg 2; arg 8; arg 1; arg 2; rw [climb]
   rw [ask_result]
   have step:=ih (j+1) (k+1) (i/2)
     (project 120 (h (branch p l (i/2) k 0 (Fts.orient i z (Fts.sibAt p v (laySlot p l+j) z)))))
   rw [Nat.div_div_eq_div_mul,← Nat.pow_succ',show j+1+m=j+(m+1) by omega,
     show k+1+m=k+(m+1) by omega] at step
   unfold requests
   conv=>lhs; arg 2; arg 1; rw [play]
   conv=>rhs; lhs; arg 2; arg 1; rw [play]
   rw [List.map_cons,List.map_cons,List.cons_append]
   exact congrArg (List.cons _) step
def below (n : Nat) :=
 climb p v l n 0 (startHeight p l+1) (initial p l)
  (bottom h p l x y (nonce v l))
theorem ascent (n : Nat) :
  tipQ p l x y (nonce v l) :: requests h (below h p l v x y n) =
  (List.range (n+1)).map (call h p l v x y):=by
 induction n with
 | zero=>rw [below,climb,requests,play]; rfl
 | succ n ih =>
  rw [List.range_succ,List.map_append,List.map_singleton,←ih,List.cons_append]
  unfold below
  rw [ascent_add,Nat.zero_add,climb]
  congr 2
  rw [requests,play]
  dsimp only
  rw [climb,play]
  rfl
theorem ordered (top : Nat) :
  requests h (HT.path p v l y top x) =
  (List.range (depth p l+1)).map (call h p l v x y):=by
 rw [requests,HT.path,play,play_link]
 dsimp only
 rw [List.map_cons,List.map_append,play]
 dsimp only
 rw [List.map_nil,List.append_nil]
 exact ascent h p l v x y (depth p l)
end A156.Auth
end
end
section
noncomputable section
namespace A156.Shared
open A156.Flow A156.Trace A156.Window A156.Frequency A156.Paid A156.Leaves A156.Run A156.Frozen
attribute [local irreducible] Wire.pack verifier signFull generate inspectBytes verify play
 worlds Top.target
variable (sk : Secret) (z : World) (a : Atlas)
theorem frozen_honest (g : World) : honest Wire.pack sk verifier g :=
 fun m v yes=>honest_verify g sk m v yes
theorem frozen_failure (g : World) :
  ¬ works Wire.pack sk verifier g ↔ Missing (control Wire.pack) sk g:=by
 refine ⟨loss Wire.pack sk verifier g (frozen_honest sk g),?_⟩
 rintro ⟨m,miss⟩ good
 obtain ⟨v,win,_⟩:=good m
 have bad:=(same_failure (renderWith Wire.pack default) g sk m Wire.pack).mpr miss
 rw [win] at bad
 contradiction
end A156.Shared
end
end
section
namespace A156.Port
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace A156.Frozen
open A156.Frequency A156.Leaves
attribute [local irreducible] Wire.pack verify verifier generate signFull play Shared.worlds
structure Bill where
 success : Bool
 genBlocks : Nat
 signBlocks : Nat
 checkBlocks : Nat
def signed (m : Message) (pk : Key) (kb sb : Nat) : Option Signature→ Session Bill
 | none => .finish ⟨false,kb,sb,0⟩
 | some s => .invoke (.verify m pk s) fun t => .finish ⟨t.1.isSome,kb,sb,t.2⟩
def keyed (sk : Secret) (m : Message) (kb : Nat) : Option Key→ Session Bill
 | none => .finish ⟨false,kb,0,0⟩
 | some k => .invoke (.sign sk m) fun y=>signed m k kb y.2 y.1
def honest (sk : Secret) (m : Message) : Session Bill :=
 .invoke (.keygen sk) fun x=>keyed sk m x.2 x.1
def bill (M : Execution) (h : World) (sk : Secret) (m : Message) :=
 (play h (simulate M (honest sk m))).2
variable {M : Execution} (ok : Refines M)
include ok
theorem effect {A : Type} (h : World) (r : Request) (k : Visible r→ Session A) :
    play h (simulate M (.invoke r k)) =
    let u:=play h (reference r)
    let v:=play h (simulate M (k (u.2,blocks u.1)))
    (u.1 ++ v.1,v.2):=by
  simp only [simulate,play_link,observed_run ok]
attribute [local irreducible] reference simulate keyed signed observe
theorem given_run {A : Type} (h : World) (r : Request) (k : Visible r→ Session A)
    {l : Log} {o : Option (Output r)} (run : play h (reference r)=(l,o)) :
    play h (simulate M (.invoke r k)) =
    let v:=play h (simulate M (k (o,blocks l)))
    (l ++ v.1,v.2):=by rw [effect ok,run]
theorem through_sign (h : World) (sk : Secret) (m : Message)
  (gs ss : Log) (pk : Key) (s : Option Signature)
  (gen : play h (reference (.keygen sk))=(gs,some pk))
  (sgn : play h (reference (.sign sk m))=(ss,s)) :
  play h (simulate M (honest sk m)) =
  let v:=play h (simulate M (signed m pk (blocks gs) (blocks ss) s))
  (gs ++ (ss ++ v.1),v.2):=by
 rw [honest,given_run ok _ _ _ gen]
 dsimp only
 rw [keyed,given_run ok _ _ _ sgn]
theorem sign_abort (h : World) (sk : Secret) (m : Message)
  (gs ss : Log) (pk : Key)
  (gen : play h (reference (.keygen sk))=(gs,some pk))
  (sgn : play h (reference (.sign sk m))=(ss,none)) :
  play h (simulate M (honest sk m)) =
  (gs ++ ss,⟨false,blocks gs,blocks ss,0⟩):=by
 simp only [through_sign ok _ _ _ gs ss pk none gen sgn,signed,simulate,play,List.append_nil]
theorem sign_ok (h : World) (sk : Secret) (m : Message)
  (gs ss vs : Log) (pk : Key) (s : Signature)
  (gen : play h (reference (.keygen sk))=(gs,some pk))
  (sgn : play h (reference (.sign sk m))=(ss,some s))
  (vr : play h (reference (.verify m pk s))=(vs,some ())) :
  play h (simulate M (honest sk m)) =
  (gs ++ (ss ++ vs),⟨true,blocks gs,blocks ss,blocks vs⟩):=by
 rw [through_sign ok _ _ _ gs ss pk _ gen sgn]
 dsimp only
 rw [signed,given_run ok _ _ _ vr]
 simp only [simulate,play,List.append_nil]
 rfl
omit ok in
theorem passing (h : World) (sk : Secret) (m : Message) (s : Signature)
  (hit : (play h (signFull Wire.pack sk m)).2=some s) :
  let pk:=(play h (generate sk)).2
  play h (reference (.verify m pk s)) =
   ((play h (verify verifier pk m s)).1,some ()):=by
 dsimp only
 rw [verify_run,honest_verify h sk m s hit]
 rfl
theorem abort_bill (h : World) (sk : Secret) (m : Message)
  (miss : (play h (signFull Wire.pack sk m)).2=none) :
  bill M h sk m =
  ⟨false,blocks (play h (generate sk)).1,blocks (play h (signFull Wire.pack sk m)).1,0⟩:=by
 have sig : play h (reference (.sign sk m)) =
   ((play h (signFull Wire.pack sk m)).1,none) :=
  (sign_run h sk m).trans (Prod.ext rfl miss)
 exact congrArg Prod.snd (sign_abort ok h sk m _ _ _ (gen_run h sk) sig)
theorem success_bill (h : World) (sk : Secret) (m : Message) (s : Signature)
  (hit : (play h (signFull Wire.pack sk m)).2=some s) :
  let pk:=(play h (generate sk)).2
  bill M h sk m =
  ⟨true,blocks (play h (generate sk)).1,blocks (play h (signFull Wire.pack sk m)).1,
   blocks (play h (verify verifier pk m s)).1⟩:=by
 have sig : play h (reference (.sign sk m)) =
   ((play h (signFull Wire.pack sk m)).1,some s) :=
  (sign_run h sk m).trans (Prod.ext rfl hit)
 exact congrArg Prod.snd (sign_ok ok h sk m _ _ _ _ s (gen_run h sk) sig (passing h sk m s hit))
theorem bill_exact (h : World) (sk : Secret) (m : Message) :
  let g:=play h (generate sk)
  let s:=play h (signFull Wire.pack sk m)
  let b:=bill M h sk m
  b.success=s.2.isSome∧b.genBlocks=blocks g.1∧b.signBlocks=blocks s.1 ∧
  b.checkBlocks=if s.2.isSome then 2253 else 0:=by
 dsimp only
 cases hit : (play h (signFull Wire.pack sk m)).2 with
 | none =>
  rw [abort_bill ok h sk m hit]
  exact ⟨rfl,rfl,rfl,rfl⟩
 | some s =>
  rw [success_bill ok h sk m s hit]
  exact ⟨rfl,rfl,rfl,(accepted_cost h _ _ _ (honest_verify h sk m s hit)).2⟩
theorem every_message (h : World) (sk : Secret) :
   (∀ m,(bill M h sk m).success=true) ↔ Shared.works Wire.pack sk verifier h:=by
 constructor
 · intro all m
   have hs:=(bill_exact ok h sk m).1.symm.trans (all m)
   obtain ⟨s,hit⟩:=Option.isSome_iff_exists.mp hs
   exact ⟨s,hit,honest_verify h sk m s hit⟩
 · intro works m
   obtain ⟨s,hit,_⟩:=works m
   rw [(bill_exact ok h sk m).1,hit]
   rfl
end A156.Port
end

