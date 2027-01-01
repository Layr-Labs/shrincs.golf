-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.CodecMachine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
section
noncomputable section
namespace A156.P2.Hard
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Paid A156.Frozen A156.P2.Wire
open scoped Classical
private theorem getElem?_eq_of_prefix {α : Type} {a b : List α} (h : a <+: b)
    {i : Nat} (hi : i < a.length) : b[i]? = a[i]? := by
  rcases h with ⟨t,rfl⟩
  exact List.getElem?_append_left hi
private theorem take_eq_of_prefix {α : Type} {a b : List α} (h : a <+: b)
    {n : Nat} (hn : n ≤ a.length) : b.take n=a.take n:=by
  rcases h with ⟨t,rfl⟩
  exact List.take_append_of_le_length hn
theorem prefix_take_of_prefix_len {α : Type} {a b : List α} (h : a <+: b)
    {n : Nat} (hn : a.length ≤ n) : a <+: b.take n:=by
  rcases h with ⟨t,rfl⟩
  rw [List.take_append,List.take_of_length_le hn]
  exact List.prefix_append a (t.take (n - a.length))
theorem newp_prefix_eq {V : Type} (r : V → V → Bool) {X' X Y' Y : List V}
    (hX : X' <+: X) (hY : Y' <+: Y)
    (hbal : X'.length=Y'.length∨X'.length=Y'.length + 1)
    {s : Nat} (hs : s < X'.length + Y'.length) :
    newp r X' Y' s = newp r X Y s := by
  unfold newp
  by_cases he : s % 2=0
  · rw [if_pos he,if_pos he]
    have hx : s / 2 < X'.length:=by omega
    have hy : s / 2 ≤ Y'.length:=by omega
    rw [getElem?_eq_of_prefix hX hx,take_eq_of_prefix hY hy]
  · rw [if_neg he,if_neg he]
    have hy : s / 2 < Y'.length:=by omega
    have hx : s / 2 + 1 ≤ X'.length:=by omega
    rw [getElem?_eq_of_prefix hY hy,take_eq_of_prefix hX hx]
theorem disc_prefix_eq {V : Type} (r : V → V → Bool) {X' X Y' Y : List V}
    (hX : X' <+: X) (hY : Y' <+: Y)
    (hbal : X'.length=Y'.length∨X'.length=Y'.length + 1)
    {k : Nat} (hk : k ≤ X'.length + Y'.length) :
    disc r X' Y' k = disc r X Y k := by
  induction k with
  | zero=>rfl
  | succ k ih =>
    unfold disc
    rw [ih (by omega),newp_prefix_eq r hX hY hbal (by omega)]
theorem disc_prefix_of_le {V : Type} (r : V→ V→ Bool) (X Y : List V)
    {k m : Nat} (h : k ≤ m) :
    disc r X Y k <+: disc r X Y m:=by
  induction m with
  | zero =>
    have hk : k=0:=by omega
    subst hk
    exact List.prefix_refl _
  | succ m ih =>
    by_cases hkm : k=m + 1
    · subst hkm; exact List.prefix_refl _
    · exact (ih (by omega)).trans (List.prefix_append _ _)
theorem disc_prefix_of_prefixes {V : Type} (r : V → V → Bool) {X' X Y' Y : List V}
    (hX : X' <+: X) (hY : Y' <+: Y)
    (hbal : X'.length=Y'.length∨X'.length=Y'.length + 1) :
    disc r X' Y' (X'.length + Y'.length) <+: disc r X Y (X.length + Y.length) := by
  rw [disc_prefix_eq r hX hY hbal (Nat.le_refl _)]
  have hlenX : X'.length ≤ X.length:=hX.length_le
  have hlenY : Y'.length ≤ Y.length:=hY.length_le
  exact disc_prefix_of_le r X Y (by omega)
theorem disc_step_left {V : Type} (r : V→ V→ Bool) (X Y : List V) (x : V)
    (heq : X.length=Y.length) :
    disc r (X ++ [x]) Y ((X ++ [x]).length + Y.length) =
      disc r X Y (X.length + Y.length) ++ (Y.filter fun y=>r x y).map fun y=>(x,y):=by
  have hlen : (X ++ [x]).length + Y.length=(X.length + Y.length) + 1:=by
    simp only [List.length_append,List.length_singleton]; omega
  rw [hlen,disc]
  have hpre:=disc_prefix_eq r (List.prefix_append X [x]) (List.prefix_refl Y)
    (.inl heq) (Nat.le_refl _)
  rw [← hpre]
  congr 1
  unfold newp
  have heven : (X.length + Y.length) % 2=0:=by omega
  have hdiv : (X.length + Y.length) / 2=X.length:=by omega
  rw [if_pos heven,hdiv]
  have hget : (X ++ [x])[X.length]? = some x:=by simp
  have htake : Y.take X.length=Y:=List.take_of_length_le (by omega)
  rw [hget,htake]
  simp
theorem disc_step_right {V : Type} (r : V→ V→ Bool) (X Y : List V) (y : V)
    (heq : X.length=Y.length + 1) :
    disc r X (Y ++ [y]) (X.length + (Y ++ [y]).length) =
      disc r X Y (X.length + Y.length) ++ (X.filter fun x=>r x y).map fun x=>(x,y):=by
  have hlen : X.length + (Y ++ [y]).length=(X.length + Y.length) + 1:=by
    simp only [List.length_append,List.length_singleton]; omega
  rw [hlen,disc]
  have hpre:=disc_prefix_eq r (List.prefix_refl X) (List.prefix_append Y [y])
    (.inr heq) (Nat.le_refl _)
  rw [← hpre]
  congr 1
  unfold newp
  have hodd : (X.length + Y.length) % 2 ≠ 0:=by omega
  have hdiv : (X.length + Y.length) / 2=Y.length:=by omega
  rw [if_neg hodd,hdiv]
  have hget : (Y ++ [y])[Y.length]? = some y:=by simp
  have htake : X.take (Y.length + 1)=X:=List.take_of_length_le (by omega)
  rw [hget,htake]
  simp
theorem forL_blocks_le {α β : Type} (f : α → CoreJob β) (xs : List α) (h : World)
    (hf : ∀ a,blocks (play h (f a).run).1 ≤ 1) :
    blocks (play h (forL f xs).run).1 ≤ xs.length:=by
  induction xs with
  | nil =>
    rw [forL,coreJob_pure_blocks]
    exact Nat.zero_le _
  | cons a xs ih =>
    rw [forL,coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,Nat.add_zero]
    have h1:=hf a
    simp only [List.length_cons]
    omega
theorem addM_cache_eval (h : World) (c : Ctx) (k i : Nat)
   (ps : List Pair) (m : List (Pair × Node))
   (hm : ∀ e ∈ m,e.2=eval h (c.ask k i 0 e.1.1 e.1.2)) :
   ∀ e ∈ eval h (addM c k i ps m),e.2=eval h (c.ask k i 0 e.1.1 e.1.2):=by
 induction ps generalizing m with
 | nil =>
   rw [addM,eval_pure]
   exact hm
 | cons p ps ih =>
   rw [addM]
   split
   · exact ih m hm
   · rw [eval_bind]
     refine ih _ fun e he => ?_
     rcases List.mem_append.mp he with hold | hnew
     · exact hm e hold
     · rcases List.mem_singleton.mp hnew with rfl
       rfl
theorem addM_subset (h : World) (c : Ctx) (k i : Nat)
   (ps : List Pair) (m : List (Pair × Node)) :
   ∀ e ∈ m,e ∈ eval h (addM c k i ps m):=by
 induction ps generalizing m with
 | nil =>
   intro e he
   rw [addM,eval_pure]
   exact he
 | cons p ps ih =>
   intro e he
   rw [addM]
   split
   · exact ih m e he
   · rw [eval_bind]
     exact ih _ e (List.mem_append_left _ he)
theorem lookup_isSome_of_mem_map_fst {m : List (Pair × Node)} {p : Pair}
    (hp : p ∈ m.map Prod.fst) : (m.lookup p).isSome=true:=by
  rcases List.mem_map.mp hp with ⟨⟨p',v⟩,hmem,rfl⟩
  cases hl : m.lookup p' with
  | some _=>rfl
  | none =>
    have:=(List.lookup_eq_none_iff.mp hl) (p',v) hmem
    simp at this
theorem lookup_getD_eq_of_cache_eval {m : List (Pair × Node)} {f : Pair→ Node}
    (hcache : ∀ e ∈ m,e.2=f e.1) {p : Pair} {v : Node} (hmem : (p,v) ∈ m) :
    (m.lookup p).getD 0=v:=by
  cases hl : m.lookup p with
  | none =>
    have:=(List.lookup_eq_none_iff.mp hl) (p,v) hmem
    simp at this
  | some w =>
    obtain ⟨xs,ys,heq,_⟩:=List.lookup_eq_some_iff.mp hl
    have hw : (p,w) ∈ m:=by rw [heq]; simp
    have h1 : w=f p:=hcache (p,w) hw
    have h2 : v=f p:=hcache (p,v) hmem
    exact h1.trans h2.symm
theorem addM_lookup_eq (h : World) (c : Ctx) (k i : Nat)
  (ps : List Pair) (m : List (Pair × Node))
  (hm : ∀ e ∈ m,e.2=eval h (c.ask k i 0 e.1.1 e.1.2))
  {p : Pair} {v : Node} (hmem : (p,v) ∈ m) :
  ((eval h (addM c k i ps m)).lookup p).getD 0=v :=
 lookup_getD_eq_of_cache_eval (f:=fun q=>eval h (c.ask k i 0 q.1 q.2))
  (addM_cache_eval h c k i ps m hm) (addM_subset h c k i ps m _ hmem)
theorem addM_skip_prefix (c : Ctx) (k i : Nat) (pre rest : List Pair)
  (m : List (Pair × Node)) (hpre : ∀ p ∈ pre,(m.lookup p).isSome=true) :
  addM c k i (pre ++ rest) m=addM c k i rest m:=by
 induction pre with
 | nil=>rfl
 | cons p pre ih =>
  simp only [List.cons_append]
  rw [addM,if_pos (hpre p List.mem_cons_self)]
  exact ih fun q hq=>hpre q (List.mem_cons_of_mem _ hq)
theorem addM_blocks_le (h : World) (c : Ctx)
   (hask : ∀ k i n x y,blocks (play h (c.ask k i n x y).run).1 ≤ 1)
   (k i : Nat) (ps : List Pair) (m : List (Pair × Node)) :
   blocks (play h (addM c k i ps m).run).1 ≤ ps.length:=by
 induction ps generalizing m with
 | nil =>
   rw [addM,coreJob_pure_blocks]
   exact Nat.zero_le _
 | cons p ps ih =>
   rw [addM]
   split
   · exact Nat.le_trans (ih m) (Nat.le_succ _)
   · rw [coreJob_bind_blocks]
     have h1:=hask k i 0 p.1 p.2
     have h2:=ih (m ++ [(p,eval h (c.ask k i 0 p.1 p.2))])
     simp only [List.length_cons]
     omega
def prior : St→ List Node
 | .tip seen=>seen
 | .join seen _ _ _ _ _=>seen.map Prod.snd
def stPot : Tr→ St→ Nat
 | .tip r,.tip seen=>r - seen.length
 | .join _ n tl tr,.join seen l r _ _ _=>(2 * n - seen.length) + stPot tl l + stPot tr r
 | _,_=>0
theorem stPot_init (t : Tr) : stPot t (St.init t)=t.hardAt:=by
 induction t with
 | tip r=>simp [St.init,stPot,Tr.hardAt]
 | join b n tl tr ihl ihr =>
  simp only [St.init,stPot,Tr.hardAt,List.length_nil,Nat.sub_zero,ihl,ihr]
def CleanStep (h : World) (stepJob : St→ CoreJob (Option VT × St)) : Prop :=
 ∀ s,(eval h (stepJob s)).2.clean=true→
  s.clean=true ∧
  ((eval h (stepJob s)).1=none→ prior (eval h (stepJob s)).2=prior s) ∧
  (∀ x,(eval h (stepJob s)).1=some x→ prior (eval h (stepJob s)).2=prior s ++ [x.val])
private theorem nodup_of_append_singleton {α : Type} {xs : List α} {v : α}
    (h : (xs ++ [v]).Nodup) : xs.Nodup∧v ∉ xs:=by
  rw [List.nodup_append] at h
  refine ⟨h.1,fun hm => ?_⟩
  exact h.2.2 v hm v List.mem_cons_self rfl
theorem fillM_clean_mono (h : World) (b : Nat) (nl nr : St→ CoreJob (Option VT × St))
   (hl : ∀ s,(eval h (nl s)).2.clean=true→ s.clean=true)
   (hr : ∀ s,(eval h (nr s)).2.clean=true→ s.clean=true)
   (fuel : Nat) (hf : Half) :
   ((eval h (fillM b nl nr fuel hf)).2.l.clean=true→ hf.l.clean=true) ∧
   ((eval h (fillM b nl nr fuel hf)).2.r.clean=true→ hf.r.clean=true):=by
 induction fuel generalizing hf with
 | zero =>
   rw [fillM,eval_pure]
   exact ⟨id,id⟩
 | succ fuel ih =>
   rw [fillM]
   split
   · rw [eval_pure]; exact ⟨id,id⟩
   · split
     · rw [eval_bind]
       cases hnl : eval h (nl hf.l) with
       | mk ov l' =>
         dsimp only
         cases ov with
         | none =>
           rw [eval_pure]
           refine ⟨fun hc=>hl hf.l (by rw [hnl]; exact hc),id⟩
         | some x =>
           let q1:=(hf.ys.filter (fun y=>agree b x.val y.val)).map (fun y=>(x,y))
           have hrec:=ih { hf with l:=l',xs:=hf.xs ++ [x],q:=q1 }
           exact ⟨fun hc=>hl hf.l (by rw [hnl]; exact hrec.1 hc),hrec.2⟩
     · rw [eval_bind]
       cases hnr : eval h (nr hf.r) with
       | mk ov r' =>
         dsimp only
         cases ov with
         | none =>
           rw [eval_pure]
           refine ⟨id,fun hc=>hr hf.r (by rw [hnr]; exact hc)⟩
         | some y =>
           let q1:=(hf.xs.filter (fun x=>agree b x.val y.val)).map (fun x=>(x,y))
           have hrec:=ih { hf with r:=r',ys:=hf.ys ++ [y],q:=q1 }
           exact ⟨hrec.1,fun hc=>hr hf.r (by rw [hnr]; exact hrec.2 hc)⟩
theorem nextM_clean_step (h : World) (c : Ctx) :
   ∀ t k i,CleanStep h (nextM c t k i)
 | .tip r,k,i=>fun s hc=>by
   cases s with
   | join _ _ _ _ _ _ =>
     unfold nextM at hc ⊢
     rw [eval_pure] at hc ⊢
     exact ⟨hc,(fun _=>rfl),fun _ hx=>by cases hx⟩
   | tip seen =>
     rw [nextM] at hc ⊢
     by_cases hlt : seen.length < r
     · rw [if_pos hlt] at hc ⊢
       rw [eval_bind,eval_pure] at hc ⊢
       change decide (seen ++ [eval h (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2)]).Nodup=true at hc
       obtain ⟨hnd,hnot⟩:=nodup_of_append_singleton (of_decide_eq_true hc)
       have hcont : seen.contains (eval h (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2))=false:=by
         cases hcv : seen.contains (eval h (c.ask k i seen.length (c.lv k i).1 (c.lv k i).2)) with
         | false=>rfl
         | true=>exact False.elim (hnot (List.mem_of_elem_eq_true hcv))
       rw [if_neg (by rw [hcont]; decide)]
       exact ⟨decide_eq_true hnd,(fun hno=>by cases hno),fun x hx=>by cases hx; rfl⟩
     · rw [if_neg hlt] at hc ⊢
       rw [eval_pure] at hc ⊢
       exact ⟨hc,(fun _=>rfl),fun _ hx=>by cases hx⟩
 | .join b n tl tr,k,i=>fun s hc=>by
   cases s with
   | tip _ =>
     unfold nextM at hc ⊢
     rw [eval_pure] at hc ⊢
     exact ⟨hc,(fun _=>rfl),fun _ hx=>by cases hx⟩
   | join seen l r xs ys q =>
     have ihl:=nextM_clean_step h c tl (k - 1) (2 * i)
     have ihr:=nextM_clean_step h c tr (k - 1) (2 * i + 1)
     have hfm:=fillM_clean_mono h b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1))
       (fun s' hs' => (ihl s' hs').1) (fun s' hs' => (ihr s' hs').1) (tl.cap + tr.cap) ⟨l, r, xs, ys, q⟩
     rw [nextM] at hc ⊢
     by_cases hlt : seen.length < n
     · rw [if_pos hlt] at hc ⊢
       rw [eval_bind] at hc ⊢
       cases hres : eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1))
           (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩) with
       | mk ok hf =>
         rw [hres] at hc hfm
         dsimp only at hc hfm ⊢
         cases ok with
         | false =>
           dsimp only at hc ⊢
           rw [eval_pure] at hc ⊢
           simp only [St.clean,Bool.and_eq_true] at hc ⊢
           exact ⟨⟨⟨hc.1.1,hfm.1 hc.1.2⟩,hfm.2 hc.2⟩,(fun _=>rfl),fun _ hx=>by cases hx⟩
         | true =>
           cases hq : hf.q with
           | nil =>
             rw [hq] at hc
             dsimp only at hc ⊢
             rw [eval_pure] at hc ⊢
             simp only [St.clean,Bool.and_eq_true] at hc ⊢
             exact ⟨⟨⟨hc.1.1,hfm.1 hc.1.2⟩,hfm.2 hc.2⟩,(fun _=>rfl),fun _ hx=>by cases hx⟩
           | cons p q' =>
             rw [hq] at hc
             dsimp only at hc ⊢
             rw [eval_bind,eval_pure] at hc ⊢
             simp only [St.clean,Bool.and_eq_true] at hc ⊢
             have hmap : (seen ++ [((p.1.val,p.2.val),
                 eval h (c.ask k i 0 p.1.val p.2.val))]).map Prod.snd =
                 seen.map Prod.snd ++ [eval h (c.ask k i 0 p.1.val p.2.val)]:=by simp
             rw [hmap] at hc
             obtain ⟨hnd,hnot⟩:=nodup_of_append_singleton (of_decide_eq_true hc.1.1)
             have hcont : (seen.map Prod.snd).contains (eval h (c.ask k i 0 p.1.val p.2.val))=false:=by
               cases hcv : (seen.map Prod.snd).contains (eval h (c.ask k i 0 p.1.val p.2.val)) with
               | false=>rfl
               | true=>exact False.elim (hnot (List.mem_of_elem_eq_true hcv))
             rw [if_neg (by rw [hcont]; decide)]
             exact ⟨⟨⟨decide_eq_true hnd,hfm.1 hc.1.2⟩,hfm.2 hc.2⟩,
               (fun hno=>by cases hno),
               fun x hx=>by cases hx; exact hmap⟩
     · rw [if_neg hlt] at hc ⊢
       rw [eval_pure] at hc ⊢
       exact ⟨hc,(fun _=>rfl),fun _ hx=>by cases hx⟩
def HalfDisc (b : Nat) (pre : List Pair) (hf : Half) : Prop :=
 hf.l.clean=true→ hf.r.clean=true→
  hf.xs.map VT.val=prior hf.l ∧
  hf.ys.map VT.val=prior hf.r ∧
  (hf.xs.length=hf.ys.length∨hf.xs.length=hf.ys.length + 1) ∧
  pre ++ hf.q.map nodes =
   disc (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) (hf.xs.length + hf.ys.length)
def StInv (h : World) (c : Ctx) : Tr→ Nat→ Nat→ St→ Prop
 | .tip r,_,_,.tip seen=>seen.length ≤ r
 | .join b n tl tr,k,i,.join seen l r xs ys q =>
   StInv h c tl (k - 1) (2 * i) l ∧
   StInv h c tr (k - 1) (2 * i + 1) r ∧
   seen.length ≤ n ∧
   (∀ e ∈ seen,e.2=eval h (c.ask k i 0 e.1.1 e.1.2)) ∧
   HalfDisc b (seen.map Prod.fst) ⟨l,r,xs,ys,q⟩
 | _,_,_,_=>False
private theorem prior_init (t : Tr) : prior (St.init t)=[]:=by
 cases t <;> rfl
theorem stInv_init (h : World) (c : Ctx) : ∀ t k i,StInv h c t k i (St.init t)
 | .tip _,_,_=>Nat.zero_le _
 | .join b _ tl tr,k,i =>
     ⟨stInv_init h c tl (k - 1) (2 * i),stInv_init h c tr (k - 1) (2 * i + 1),
      Nat.zero_le _,(fun _ he=>by cases he),
      fun _ _=>⟨by simp [prior_init],by simp [prior_init],.inl rfl,rfl⟩⟩
private theorem map_nodes_filter_left {b : Nat} (x : VT) (ys : List VT) :
    ((ys.filter fun y=>agree b x.val y.val).map fun y=>(x,y)).map nodes =
      ((ys.map VT.val).filter fun yv=>agree b x.val yv).map fun yv=>(x.val,yv):=by
  induction ys with
  | nil=>rfl
  | cons y ys ih =>
    simp only [List.filter_cons,List.map_cons]
    cases ha : agree b x.val y.val <;> simp [nodes,ih]
private theorem map_nodes_filter_right {b : Nat} (xs : List VT) (y : VT) :
    ((xs.filter fun x=>agree b x.val y.val).map fun x=>(x,y)).map nodes =
      ((xs.map VT.val).filter fun xv=>agree b xv y.val).map fun xv=>(xv,y.val):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.filter_cons,List.map_cons]
    cases ha : agree b x.val y.val <;> simp [nodes,ih]
theorem fillM_inv_pot (h : World) (b : Nat)
   (nl nr : St→ CoreJob (Option VT × St))
   (InvL InvR : St→ Prop) (pl pr : St→ Nat)
   (hcl : CleanStep h nl) (hcr : CleanStep h nr)
   (hil : ∀ s,InvL s→
     InvL (eval h (nl s)).2 ∧
     blocks (play h (nl s).run).1 + pl (eval h (nl s)).2 ≤ pl s)
   (hir : ∀ s,InvR s→
     InvR (eval h (nr s)).2 ∧
     blocks (play h (nr s).run).1 + pr (eval h (nr s)).2 ≤ pr s)
   (fuel : Nat) (hf : Half) (hL : InvL hf.l) (hR : InvR hf.r) :
   let hf' := (eval h (fillM b nl nr fuel hf)).2
   InvL hf'.l∧InvR hf'.r ∧
   blocks (play h (fillM b nl nr fuel hf).run).1 + pl hf'.l + pr hf'.r ≤ pl hf.l + pr hf.r ∧
   (∀ pre,HalfDisc b pre hf→ HalfDisc b pre hf'):=by
 induction fuel generalizing hf with
 | zero =>
   rw [fillM,coreJob_pure_blocks,eval_pure]
   dsimp only
   exact ⟨hL,hR,by omega,fun _ hd=>hd⟩
 | succ fuel ih =>
   rw [fillM]
   split
   · rw [coreJob_pure_blocks,eval_pure]
     dsimp only
     exact ⟨hL,hR,by omega,fun _ hd=>hd⟩
   · rename_i hqne
     have hqnil : hf.q=[]:=by
       cases hq : hf.q with
       | nil=>rfl
       | cons _ _=>simp [hq] at hqne
     split
     · rename_i hlen
       rw [coreJob_bind_blocks,eval_bind]
       obtain ⟨hL',hpotL⟩:=hil hf.l hL
       have hcsL:=hcl hf.l
       cases hnl : eval h (nl hf.l) with
       | mk ov l' =>
         rw [hnl] at hL' hpotL hcsL
         dsimp only at hL' hpotL hcsL ⊢
         cases ov with
         | none =>
           rw [coreJob_pure_blocks,eval_pure]
           dsimp only
           refine ⟨hL', hR, by omega, fun pre hd hcl' hcr' => ?_⟩
           obtain ⟨hcl0,hpri,_⟩:=hcsL hcl'
           obtain ⟨hx,hy,hbl,hdisc⟩:=hd hcl0 hcr'
           exact ⟨hx.trans (hpri rfl).symm,hy,hbl,hdisc⟩
         | some x =>
           let q1:=(hf.ys.filter (fun y=>agree b x.val y.val)).map (fun y=>(x,y))
           let hf1 : Half:={ hf with l:=l',xs:=hf.xs ++ [x],q:=q1 }
           obtain ⟨hL2, hR2, hpot2, hdisc2⟩ := ih hf1 hL' hR
           refine ⟨hL2, hR2, by dsimp only [hf1, q1] at hpot2 ⊢; omega, fun pre hd => hdisc2 pre fun hcl' hcr' => ?_⟩
           obtain ⟨hcl0,_,hpri⟩:=hcsL hcl'
           obtain ⟨hx,hy,_,hdisc⟩:=hd hcl0 hcr'
           have hx1 : (hf.xs ++ [x]).map VT.val = prior l' := by
             rw [List.map_append,List.map_singleton,hx,hpri x rfl]
           have hlen1 : (hf.xs ++ [x]).length=hf.ys.length + 1:=by
             simp only [List.length_append,List.length_singleton,hlen]
           refine ⟨hx1,hy,.inr hlen1,?_⟩
           rw [hqnil,List.map_nil,List.append_nil] at hdisc
           have hstep:=disc_step_left (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) x.val
             (by simp [hlen])
           have hlen_map : (hf.xs.map VT.val ++ [x.val]).length + (hf.ys.map VT.val).length =
               (hf.xs ++ [x]).length + hf.ys.length:=by simp
           dsimp only [hf1,q1]
           rw [List.map_append,List.map_singleton,← hlen_map,hstep]
           simp only [List.length_map,← hdisc,map_nodes_filter_left]
     · rename_i hne
       rw [coreJob_bind_blocks,eval_bind]
       obtain ⟨hR',hpotR⟩:=hir hf.r hR
       have hcsR:=hcr hf.r
       cases hnr : eval h (nr hf.r) with
       | mk ov r' =>
         rw [hnr] at hR' hpotR hcsR
         dsimp only at hR' hpotR hcsR ⊢
         cases ov with
         | none =>
           rw [coreJob_pure_blocks,eval_pure]
           dsimp only
           refine ⟨hL, hR', by omega, fun pre hd hcl' hcr' => ?_⟩
           obtain ⟨hcr0,hpri,_⟩:=hcsR hcr'
           obtain ⟨hx, hy, hbl, hdisc⟩ := hd hcl' hcr0
           exact ⟨hx,hy.trans (hpri rfl).symm,hbl,hdisc⟩
         | some y =>
           let q1:=(hf.xs.filter (fun x=>agree b x.val y.val)).map (fun x=>(x,y))
           let hf1 : Half:={ hf with r:=r',ys:=hf.ys ++ [y],q:=q1 }
           obtain ⟨hL2,hR2,hpot2,hdisc2⟩:=ih hf1 hL hR'
           refine ⟨hL2, hR2, by dsimp only [hf1, q1] at hpot2 ⊢; omega, fun pre hd => hdisc2 pre fun hcl' hcr' => ?_⟩
           obtain ⟨hcr0,_,hpri⟩:=hcsR hcr'
           obtain ⟨hx, hy, hbl, hdisc⟩ := hd hcl' hcr0
           have hxy : hf.xs.length=hf.ys.length + 1:=by omega
           have hy1 : (hf.ys ++ [y]).map VT.val = prior r' := by
             rw [List.map_append,List.map_singleton,hy,hpri y rfl]
           have hlen1 : hf.xs.length=(hf.ys ++ [y]).length:=by
             simp only [List.length_append,List.length_singleton,hxy]
           refine ⟨hx,hy1,.inl hlen1,?_⟩
           rw [hqnil,List.map_nil,List.append_nil] at hdisc
           have hstep:=disc_step_right (agree b) (hf.xs.map VT.val) (hf.ys.map VT.val) y.val
             (by simp [hxy])
           have hlen_map : (hf.xs.map VT.val).length + (hf.ys.map VT.val ++ [y.val]).length =
               hf.xs.length + (hf.ys ++ [y]).length:=by simp
           dsimp only [hf1,q1]
           rw [List.map_append,List.map_singleton,← hlen_map,hstep]
           simp only [List.length_map,← hdisc,map_nodes_filter_right]
theorem nextM_inv_pot (h : World) (c : Ctx)
   (hask : ∀ k i n x y,blocks (play h (c.ask k i n x y).run).1 ≤ 1) :
   ∀ t k i s,StInv h c t k i s→
     StInv h c t k i (eval h (nextM c t k i s)).2 ∧
     blocks (play h (nextM c t k i s).run).1 + stPot t (eval h (nextM c t k i s)).2 ≤ stPot t s
 | .tip r,k,i,.tip seen,hinv=>by
   rw [nextM]
   split
   · rename_i hlt
     rw [coreJob_bind_blocks,coreJob_pure_blocks,eval_bind,eval_pure]
     have h1:=hask k i seen.length (c.lv k i).1 (c.lv k i).2
     change (seen ++ [_]).length ≤ r∧_
     simp only [stPot,List.length_append,List.length_singleton]
     omega
   · rw [coreJob_pure_blocks,eval_pure]
     dsimp only
     exact ⟨hinv,by omega⟩
 | .join b n tl tr,k,i,.join seen l r xs ys q,⟨hL,hR,hlen,hcache,hdisc⟩=>by
   rw [nextM]
   split
   · rename_i hlt
     rw [coreJob_bind_blocks,eval_bind]
     obtain ⟨hL',hR',hpot,hdisc'⟩:=fillM_inv_pot h b
       (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1))
       (StInv h c tl (k - 1) (2 * i)) (StInv h c tr (k - 1) (2 * i + 1))
       (stPot tl) (stPot tr)
       (nextM_clean_step h c tl (k - 1) (2 * i))
       (nextM_clean_step h c tr (k - 1) (2 * i + 1))
       (nextM_inv_pot h c hask tl (k - 1) (2 * i))
       (nextM_inv_pot h c hask tr (k - 1) (2 * i + 1))
       (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩ hL hR
     have hdisc_after := hdisc' (seen.map Prod.fst) hdisc
     cases hres : eval h (fillM b (nextM c tl (k - 1) (2 * i)) (nextM c tr (k - 1) (2 * i + 1))
         (tl.cap + tr.cap) ⟨l,r,xs,ys,q⟩) with
     | mk ok hf =>
       rw [hres] at hL' hR' hpot hdisc_after
       dsimp only at hL' hR' hpot hdisc_after ⊢
       cases ok with
       | false =>
         rw [coreJob_pure_blocks,eval_pure]
         refine ⟨⟨hL',hR',hlen,hcache,hdisc_after⟩,?_⟩
         simp only [stPot] at hpot ⊢
         omega
       | true =>
         cases hq : hf.q with
         | nil =>
           rw [coreJob_pure_blocks,eval_pure]
           have hdisc_nil : HalfDisc b (seen.map Prod.fst) ⟨hf.l,hf.r,hf.xs,hf.ys,[]⟩:=by
             intro hcl hcr
             obtain ⟨hx,hy,hbl,hd⟩:=hdisc_after hcl hcr
             rw [hq] at hd
             exact ⟨hx,hy,hbl,hd⟩
           refine ⟨⟨hL',hR',hlen,hcache,hdisc_nil⟩,?_⟩
           simp only [stPot] at hpot ⊢
           omega
         | cons p q' =>
           rw [coreJob_bind_blocks,coreJob_pure_blocks,eval_bind,eval_pure]
           have h1:=hask k i 0 p.1.val p.2.val
           refine ⟨⟨hL',hR',by simp; omega,?_,?_⟩,?_⟩
           · intro e he
             rcases List.mem_append.mp he with hold | hnew
             · exact hcache e hold
             · rcases List.mem_singleton.mp hnew with rfl
               rfl
           · intro hcl hcr
             obtain ⟨hx,hy,hbl,hd⟩:=hdisc_after hcl hcr
             refine ⟨hx,hy,hbl,?_⟩
             rw [hq,List.map_cons] at hd
             simpa [List.map_append,List.append_assoc,nodes] using hd
           · simp only [stPot,List.length_append,List.length_singleton] at hpot ⊢
             omega
   · rw [coreJob_pure_blocks,eval_pure]
     dsimp only
     exact ⟨⟨hL,hR,hlen,hcache,hdisc⟩,by omega⟩
 | .tip _,_,_,.join ..,hinv=>False.elim hinv
 | .join ..,_,_,.tip _,hinv=>False.elim hinv
theorem batchM_blocks_and_prefix (h : World) (c : Ctx)
   (hask : ∀ k i n x y,blocks (play h (c.ask k i n x y).run).1 ≤ 1) :
   ∀ t k i s,StInv h c t k i s→ s.clean=true→
     blocks (play h (batchM c t k i s).run).1 ≤ stPot t s ∧
     prior s <+: (eval h (batchM c t k i s)).1
 | .tip r,k,i,.tip seen,hlen,_=>by
   rw [batchM,coreJob_bind_blocks,coreJob_pure_blocks,eval_bind,eval_pure,Nat.add_zero]
   have hfor:=forL_blocks_le
     (fun n=>do let v ← c.ask k i n (c.lv k i).1 (c.lv k i).2; pure v)
     ((List.range r).drop seen.length) h fun n =>
       hask k i n (c.lv k i).1 (c.lv k i).2
   rw [List.length_drop,List.length_range] at hfor
   exact ⟨hfor,List.prefix_append seen _⟩
 | .join b n tl tr,k,i,.join seen l r xs ys q,⟨hL,hR,hlen,hcache,hdisc⟩,hclean=>by
   simp only [St.clean,Bool.and_eq_true] at hclean
   obtain ⟨hblL,hpreL⟩:=batchM_blocks_and_prefix h c hask tl (k - 1) (2 * i) l hL hclean.1.2
   obtain ⟨hblR,hpreR⟩:=batchM_blocks_and_prefix h c hask tr (k - 1) (2 * i + 1) r hR hclean.2
   obtain ⟨hx,hy,hbal,hdeq⟩:=hdisc hclean.1.2 hclean.2
   let L:=eval h (batchM c tl (k - 1) (2 * i) l)
   let R:=eval h (batchM c tr (k - 1) (2 * i + 1) r)
   let F:=dl b n L.1 R.1
   let C:=(pairs b L.2 R.2).take n
   have hXpre : xs.map VT.val <+: L.1:=by rw [hx]; exact hpreL
   have hYpre : ys.map VT.val <+: R.1:=by rw [hy]; exact hpreR
   have hbal_map : (xs.map VT.val).length=(ys.map VT.val).length ∨
       (xs.map VT.val).length=(ys.map VT.val).length + 1:=by
     simp only [List.length_map]; exact hbal
   have hdisc_pre : disc (agree b) (xs.map VT.val) (ys.map VT.val) (xs.length + ys.length) <+:
       disc (agree b) L.1 R.1 (L.1.length + R.1.length):=by
     have:=disc_prefix_of_prefixes (agree b) hXpre hYpre hbal_map
     simpa only [List.length_map] using this
   have hseen_pre_disc : seen.map Prod.fst <+:
       disc (agree b) L.1 R.1 (L.1.length + R.1.length):=by
     have h1 : seen.map Prod.fst <+: seen.map Prod.fst ++ q.map nodes:=List.prefix_append _ _
     rw [hdeq] at h1
     exact h1.trans hdisc_pre
   have hseen_pre_F : seen.map Prod.fst <+: F :=
     prefix_take_of_prefix_len hseen_pre_disc (by simp [hlen])
   rcases hseen_pre_F with ⟨Frest,hF_eq⟩
   have hF_len : F.length ≤ n:=by
     dsimp only [F,dl]
     exact List.length_take_le n _
   have hC_len : C.length ≤ n:=List.length_take_le n _
   have hFrest_len : Frest.length ≤ n - seen.length:=by
     have hlen_eq : seen.length + Frest.length=F.length:=by
       have:=congrArg List.length hF_eq
       simpa [List.length_append,List.length_map] using this
     omega
   have hskip : addM c k i (F ++ C.map fun p=>(p.1.val,p.2.val)) seen =
       addM c k i (Frest ++ C.map fun p=>(p.1.val,p.2.val)) seen:=by
     rw [← hF_eq,List.append_assoc]
     exact addM_skip_prefix c k i (seen.map Prod.fst) _ seen
       fun p hp=>lookup_isSome_of_mem_map_fst hp
   rw [batchM,coreJob_bind_blocks,coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,
     eval_bind,eval_bind,eval_bind,eval_pure,Nat.add_zero]
   change blocks (play h (batchM c tl (k - 1) (2 * i) l).run).1 +
       (blocks (play h (batchM c tr (k - 1) (2 * i + 1) r).run).1 +
        blocks (play h (addM c k i (F ++ C.map fun p=>(p.1.val,p.2.val)) seen).run).1) ≤ _ ∧
     seen.map Prod.snd <+: F.map fun p =>
       ((eval h (addM c k i (F ++ C.map fun p=>(p.1.val,p.2.val)) seen)).lookup p).getD 0
   constructor
   · rw [hskip]
     have hadd:=addM_blocks_le h c hask k i (Frest ++ C.map fun p=>(p.1.val,p.2.val)) seen
     simp only [List.length_append,List.length_map] at hadd
     simp only [stPot]
     omega
   · have heq_map : (seen.map Prod.fst).map (fun p =>
         ((eval h (addM c k i (F ++ C.map fun p=>(p.1.val,p.2.val)) seen)).lookup p).getD 0) =
         seen.map Prod.snd:=by
       rw [List.map_map]
       refine List.map_congr_left fun e he => ?_
       exact addM_lookup_eq h c k i _ seen hcache he
     generalize eval h (addM c k i (F ++ C.map fun p=>(p.1.val,p.2.val)) seen)=m at heq_map ⊢
     rw [← hF_eq,List.map_append,heq_map]
     exact List.prefix_append _ _
 | .tip _,_,_,.join ..,hinv,_=>False.elim hinv
 | .join ..,_,_,.tip _,hinv,_=>False.elim hinv
def CursorInv (h : World) : Cursor→ Prop
 | .batch _=>True
 | .lazy c _ _ l r k hf =>
   (∀ k' i n x y, blocks (play h (c.ask k' i n x y).run).1 ≤ 1) ∧
   StInv h c l (k - 1) 0 hf.l ∧
   StInv h c r (k - 1) 1 hf.r
def cursorPot : Cursor→ Nat
 | .batch _=>0
 | .lazy _ _ _ l r _ hf=>stPot l hf.l + stPot r hf.r
theorem startCursor_inv (h : World) (c : Ctx)
  (hask : ∀ k i n x y,blocks (play h (c.ask k i n x y).run).1 ≤ 1)
  (k : Nat) (tr : Tr) :
  CursorInv h (startCursor c k tr):=by
 cases tr with
 | tip _=>trivial
 | join b n tl tr =>
  exact ⟨hask,stInv_init h c tl (k - 1) 0,stInv_init h c tr (k - 1) 1⟩
theorem startCursor_pot (c : Ctx) (k : Nat) (tr : Tr) :
  cursorPot (startCursor c k tr)=tr.hard:=by
 cases tr with
 | tip _=>rfl
 | join b n tl tr =>
  simp only [startCursor,cursorPot,Tr.hard,stPot_init]
theorem advance_pot_le (h : World) (cur : Cursor) (hinv : CursorInv h cur) :
   blocks (play h (advance cur).run).1 ≤ cursorPot cur ∧
   ∀ cur' pk, eval h (advance cur) = some (cur', pk) →
     CursorInv h cur' ∧
     blocks (play h (advance cur).run).1 + cursorPot cur' ≤ cursorPot cur := by
 cases cur with
 | batch ps =>
   rw [advance,coreJob_pure_blocks,eval_pure]
   refine ⟨Nat.zero_le _, fun cur' pk heq => ?_⟩
   cases ps with
   | nil=>cases heq
   | cons p ps' =>
     simp only [fromList,Option.some.injEq,Prod.mk.injEq] at heq
     rw [← heq.1]
     exact ⟨trivial,Nat.le_refl 0⟩
 | lazy c b n l r k hf =>
   obtain ⟨hask,hL,hR⟩:=hinv
   obtain ⟨hL',hR',hpot,_⟩:=fillM_inv_pot h b
     (nextM c l (k - 1) 0) (nextM c r (k - 1) 1)
     (StInv h c l (k - 1) 0) (StInv h c r (k - 1) 1)
     (stPot l) (stPot r)
     (nextM_clean_step h c l (k - 1) 0)
     (nextM_clean_step h c r (k - 1) 1)
     (nextM_inv_pot h c hask l (k - 1) 0)
     (nextM_inv_pot h c hask r (k - 1) 1)
     (l.cap + r.cap) hf hL hR
   rw [advance,coreJob_bind_blocks,eval_bind]
   cases hres : eval h (fillM b (nextM c l (k - 1) 0) (nextM c r (k - 1) 1) (l.cap + r.cap) hf) with
   | mk _ a =>
     rw [hres] at hL' hR' hpot
     dsimp only at hL' hR' hpot ⊢
     cases hq : a.q with
     | cons p ps =>
       dsimp only
       rw [coreJob_pure_blocks,eval_pure,Nat.add_zero]
       refine ⟨by simp only [cursorPot]; omega, fun cur' pk heq => ?_⟩
       simp only [Option.some.injEq,Prod.mk.injEq] at heq
       rw [← heq.1]
       exact ⟨⟨hask,hL',hR'⟩,by simp only [cursorPot]; omega⟩
     | nil =>
       dsimp only
       by_cases hclean : (a.l.clean && a.r.clean)=true
       · rw [if_pos hclean]
         simp only [Bool.and_eq_true] at hclean
         obtain ⟨hblL, _⟩ := batchM_blocks_and_prefix h c hask l (k - 1) 0 a.l hL' hclean.1
         obtain ⟨hblR, _⟩ := batchM_blocks_and_prefix h c hask r (k - 1) 1 a.r hR' hclean.2
         rw [coreJob_bind_blocks,coreJob_bind_blocks,coreJob_pure_blocks,
           eval_bind,eval_bind,eval_pure,Nat.add_zero]
         refine ⟨by simp only [cursorPot]; omega, fun cur' pk heq => ?_⟩
         cases hlist : ((pairs b (eval h (batchM c l (k - 1) 0 a.l)).2
             (eval h (batchM c r (k - 1) 1 a.r)).2).filter (newPair a)).take
             (n - (pairs b a.xs a.ys).length) with
         | nil=>rw [hlist] at heq; cases heq
         | cons q0 qs =>
           rw [hlist] at heq
           simp only [fromList,Option.some.injEq,Prod.mk.injEq] at heq
           rw [← heq.1]
           exact ⟨trivial,by simp only [cursorPot]; omega⟩
       · rw [if_neg hclean,coreJob_pure_blocks,eval_pure,Nat.add_zero]
         refine ⟨by simp only [cursorPot]; omega,fun _ _ heq=>by cases heq⟩
private theorem done_blocks {A : Type} (a : A) (h : World) :
    blocks (play h (.done a)).1=0:=rfl
private theorem ask_blocks {A : Type} (q : Query) (k : Answer→ Job A) (h : World) :
    blocks (play h (.ask q k)).1=(q.1 + 1) + blocks (play h (k (h q))).1:=by
  simp [play,blocks]
theorem paused_search_blocks_le (seed : Key) (p : Position) (l : Layer) (nd : Node)
   (m rem : Nat) (x : Material) (b : Basis) (cur : Cursor) (h : World)
   (hinv : CursorInv h cur) :
   blocks (play h (search (fun u=>(pull seed p l u).run) p l nd m rem
     {x with paused:=some (b,cur)})).1 ≤ cursorPot cur + m:=by
 induction m generalizing rem x b cur with
 | zero =>
   rw [search,done_blocks]
   exact Nat.zero_le _
 | succ m ih =>
   rw [search]
   have hpull : (pull seed p l {x with paused:=some (b,cur)}).run =
       link (advance cur).run fun found =>
         .done (found.map fun y=>(pause {x with paused:=some (b,cur)} b y.1 y.2,nodes y.2)):=rfl
   rw [link_blocks,hpull,link_blocks]
   obtain ⟨hadv_le,hadv_some⟩:=advance_pot_le h cur hinv
   cases ha : eval h (advance cur) with
   | none =>
     have hplay_eq : (play h (advance cur).run).2=none:=ha
     have hplay_res : (play h (link (advance cur).run fun found =>
         .done (found.map fun y =>
           (pause {x with paused:=some (b,cur)} b y.1 y.2,nodes y.2)))).2=none:=by
       rw [play_link]; dsimp only; rw [hplay_eq]; rfl
     rw [hplay_res,hplay_eq,done_blocks,done_blocks]
     omega
   | some pair =>
     rcases pair with ⟨cur',pk⟩
     obtain ⟨hinv', hpot'⟩ := hadv_some cur' pk ha
     have hplay_eq : (play h (advance cur).run).2=some (cur',pk):=ha
     have hplay_res : (play h (link (advance cur).run fun found =>
         .done (found.map fun y =>
           (pause {x with paused:=some (b,cur)} b y.1 y.2,nodes y.2)))).2 =
         some (pause {x with paused := some (b, cur)} b cur' pk, nodes pk) := by
       rw [play_link]; dsimp only; rw [hplay_eq]; rfl
     rw [hplay_res,hplay_eq,done_blocks,Nat.add_zero]
     dsimp only
     rw [ask_blocks,wotsKey_block]
     split
     · rw [done_blocks]
       omega
     · cases htr : transition rem (judge l nd (h (wotsKey p l (nodes pk)))) with
       | none =>
         rw [done_blocks]
         omega
       | some rem' =>
         dsimp only
         have hrec := ih rem' {x with pick := pk} b cur' hinv'
         have hpause_eq : pause {x with paused := some (b, cur)} b cur' pk =
             {{x with pick:=pk} with paused:=some (b,cur')}:=rfl
         rw [hpause_eq]
         dsimp only at hrec ⊢
         omega
end A156.P2.Hard
end
end
section
namespace A156.Frozen
open A156.Flow A156.Window A156.Paid A156.Trace A156.Sampling
open A156.Early A156.Early.FlowBridge
variable (r : Renderer) (sk : Secret)
theorem prfPolicy : PrfPolicy (signer r) sk :=
 ⟨policy r sk,matcher_noPrf r sk,
  fun t d l _ x=>prepare_noPrf r sk t d l x,
  next_noPrf r sk,finish_noPrf r sk⟩
attribute [local irreducible] table scan attempt topRows
end A156.Frozen
end
section
noncomputable section
namespace A156.Early.FrozenO1
open A156.Trace A156.Frequency A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Detach A156.Frozen
open A156.Early.Weighted A156.Early.Falling A156.Early.FlowBridge
open scoped Classical
attribute [local irreducible] topRows table attempt scan search after retained signFull generate
abbrev ctrlSigner (pack : Packer) : Signer Material :=
 Frozen.signer (Frozen.renderWith pack default)
theorem frozen_hasSheet_iff_retained (render : Renderer) (sk : Secret) (h : World) :
  HasSheet (Detach.background (Frozen.signer render) sk h) ↔
   (play h (Frozen.retained (seedOf sk))).2.2 ≠ none:=by
 rw [Frozen.sheet_iff render sk h,Frozen.table_eq render h (seedOf sk)]
 dsimp only [Frozen.forget]
 cases (play h (Frozen.retained (seedOf sk))).2.2 with
 | none=>simp
 | some _=>simp
theorem generate_noPrf (pack : Packer) (sk : Secret) :
  Reads NoPrf (Frozen.generate sk):=by
 intro h x mem
 rw [Frozen.key_eq (Frozen.renderWith pack default) sk h] at mem
 exact keygen_noPrf (Frozen.prfPolicy (Frozen.renderWith pack default) sk) h x mem
structure VerifierNoPrf (u : Verifier) : Prop where
 fts_noPrf : ∀ d v,Reads NoPrf (u.fts d v)
 recover_noPrf : ∀ p v l ds nd top,Reads NoPrf (u.recover p v l ds nd top)
private theorem layer_noPrf (u : Verifier) (hu : VerifierNoPrf u)
   (v : Codec.CodecValue) (p : Position) (top : Nat) (l : Layer) (pair : Pair)
   (next : Pair→ Job Bool) (hnext : ∀ q,Reads NoPrf (next q)) :
   Reads NoPrf (A156.Flow.layer u v p top l pair next):=by
 unfold A156.Flow.layer
 refine read_ask _ _ (wots_noPrf p l pair) (fun z => ?_)
 split
 · exact read_link (hu.recover_noPrf p v l _ _ top) hnext
 · exact read_done false
theorem verify_noPrf (u : Verifier) (hu : VerifierNoPrf u)
   (pk : Key) (m : Message) (sig : Signature) :
   Reads NoPrf (verify u pk m sig):=by
 unfold verify check
 cases Codec.decode sig with
 | none=>exact read_done false
 | some v =>
   refine read_ask _ _ (hash_noPrf (BitVec.ofFin v.salt) m) (fun z => ?_)
   split
   · unfold paths
     refine read_link (hu.fts_noPrf _ v) (fun x =>
       layer_noPrf u hu v _ _ 0 x _ (fun y =>
       layer_noPrf u hu v _ _ 1 y _ (fun w =>
       layer_noPrf u hu v _ _ 2 w _ (fun r =>
       layer_noPrf u hu v _ _ 3 r _ (fun pair =>
         read_ask _ _ (core_noPrf (root_core pair)) (fun _=>read_done _))))))
   · exact read_done false
end A156.Early.FrozenO1
end
end
section
namespace A156.Frozen
open A156.Flow A156.Trace A156.Sampling A156.Window A156.Paid
open A156.Codec (CodecValue)
namespace HT
def base : Layer→ Nat
 | 0=>46 | 1=>67 | 2=>89 | _=>110
def nonce (v : CodecValue) : Layer→ Nat
 | 0=>v.nonces.n0.val | 1=>v.nonces.n1.val
 | 2=>v.nonces.n2.val | _=>v.nonces.n3.val
def startHeight (p : Position) (l : Layer):=shorten l.val (leafAt p l)
def index (p : Position) (l : Layer):=leafIndex l.val (leafAt p l)
def pathLen (p : Position) (l : Layer):=ht l.val - startHeight p l
def width (p : Position) (l : Layer):=pathLen p l - 1 - (if l=3 then 1 else 0)
def laySlot (p : Position) : Layer→ Nat
 | 0=>Fts.uLog p
 | 1=>Fts.uLog p + width p 0
 | 2=>Fts.uLog p + width p 0 + width p 1
 | _=>Fts.uLog p + width p 0 + width p 1 + width p 2
def topJoin (top : Nat) (cur : Node) : Node :=
 BitVec.ofNat 129 (top * 2^19 + cur.toNat % 2^19)
def branch (p : Position) (l : Layer) (i k n : Nat) (pr : Pair) : Query :=
 circuit 3 l.val (treeAt p l) i k n [pr.1,pr.2]
def basic (p : Position) (l : Layer) (j i : Nat) (x : Node) : Query :=
 circuit 0 l.val (treeAt p l) (leafAt p l) j i [x]
def folded (p : Position) (l : Layer) (es : List Node) (j i : Nat) (x : Node) : Query :=
 let w:=alphabet l - 1
 let a:=lengthAt l - 7
 let m:=2*((w-1-i)%((a+1)/2))
 circuit 1 l.val (treeAt p l) (leafAt p l) j i [x,es.getD m 0,es.getD (m+1) 0]
def phased (p : Position) (l : Layer) (es ms : List Node) (j i : Nat) (x : Node) : Query :=
 let z:=endPair l es ms i
 circuit 1 l.val (treeAt p l) (leafAt p l) j i [x,z.1,z.2]
def compress (p : Position) (l : Layer) (ys : List Node) : Query :=
 circuit (Bills.leafKind l) l.val (treeAt p l) (leafAt p l) 0 0 ys
def suffixes (v : CodecValue) (l : Layer) (mk : Nat→ Nat→ Node→ Query) :
  List Nat→ Nat→ Job (List Node)
 | [],_ => .done []
 | d::ds,j =>
  link (chain (mk j) d (alphabet l - 1 - d) (Fts.chainAt v (base l + j))) fun x =>
   link (suffixes v l mk ds (j+1)) fun xs => .done (x::xs)
def leaf (p : Position) (v : CodecValue) (l : Layer) (ds : List Nat) : Job Node :=
 let a:=lengthAt l - 7
 link (suffixes v l (basic p l) (ds.take a) 0) fun es =>
 link (suffixes v l (folded p l es) ((ds.drop a).take (midCount l)) a) fun ms =>
 link (suffixes v l (phased p l es ms) ((ds.drop a).drop (midCount l)) (a+midCount l)) fun zs =>
 Fts.step120 (compress p l (if l=3 then ms else zs))
def climb (p : Position) (v : CodecValue) (l : Layer) :
  Nat→ Nat→ Nat→ Nat→ Node→ Job Node
 | 0,_,_,_,x => .done x
 | n+1,j,k,i,x =>
  let y:=Fts.sibAt p v (laySlot p l+j) x
  .ask (branch p l (i/2) k 0 (Fts.orient i x y)) fun a =>
   climb p v l n (j+1) (k+1) (i/2) (project 120 a)
def lastPair (p : Position) (v : CodecValue) (l : Layer) (top : Nat) (x : Node) : Pair :=
 let n:=pathLen p l - 2
 let y:=if l=3 then topJoin top x else Fts.sibAt p v (laySlot p l + n) x
 Fts.orient (index p l / 2^(n+1)) x y
def path (p : Position) (v : CodecValue) (l : Layer)
  (first : Node) (top : Nat) (x : Node) : Job Pair :=
 let i:=index p l
 let k:=startHeight p l
 .ask (branch p l (i/2) k (nonce v l) (Fts.orient i x first)) fun a =>
  link (climb p v l (pathLen p l - 2) 0 (k+1) (i/2) (project 120 a)) fun z =>
   .done (lastPair p v l top z)
end HT
def recover (p : Position) (v : CodecValue) (l : Layer) (ds : List Nat)
  (first : Node) (top : Nat) : Job Pair :=
 link (HT.leaf p v l ds) (HT.path p v l first top)
def verifier : Verifier:=Fts.verifier recover
theorem verifier_callbacks : verifier.fts=Fts.fts∧verifier.recover=recover:=⟨rfl,rfl⟩
end A156.Frozen
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Trace A156.Paid A156.Window A156.Sampling A156.Detach
open A156.Codec (CodecValue)
structure Addr where
 kind : Nat
 idx : Nat
 arg : Nat
 step : Nat
 count : Nat
 deriving DecidableEq,Repr
def pack (p : Position) (l : Layer) (a : Addr) (ns : List Node) :=
 circuit a.kind l.val (treeAt p l) a.idx a.arg a.step ns
inductive Ordered (p : Position) (l : Layer) : Log→ List Addr→ Prop where
 | nil : Ordered p l [] []
 | cons {xs : Log} {as : List Addr} (a : Addr) (ns : List Node) (z : Answer)
     (size : ns.length=a.count) (tail : Ordered p l xs as) :
     Ordered p l ((pack p l a ns,z)::xs) (a::as)
variable {p : Position} {l : Layer} {xs ys : Log} {us vs : List Addr}
theorem Ordered.append (x : Ordered p l xs us) (y : Ordered p l ys vs) :
  Ordered p l (xs ++ ys) (us ++ vs):=by
 induction x with
 | nil=>exact y
 | cons a ns z eq _ ih=>exact .cons a ns z eq ih
theorem Ordered.emits (x : Ordered p l xs us) : Bills.Emits xs (us.map Addr.kind):=by
 induction x with
 | nil=>exact .nil
 | cons a ns z _ _ ih =>
  exact .cons a.kind l.val (treeAt p l) a.idx a.arg a.step ns z ih
theorem Ordered.reads (x : Ordered p l xs us) : ∀ q ∈ xs.map Prod.fst,Core q:=by
 induction x with
 | nil=>simp
 | cons a ns z _ _ ih =>
   intro q mem
   rcases List.mem_cons.mp mem with rfl | h
   · exact circuit_core ..
   exact ih q h
def stages (k i j c : Nat) : Nat→ Nat→ List Addr
 | 0,_=>[]
 | n+1,t=>⟨k,i,j,t,c⟩ :: stages k i j c n (t+1)
def chains (l : Layer) (k i c : Nat) : List Nat→ Nat→ List Addr
 | [],_=>[]
 | d::ds,j=>stages k i j c d (alphabet l - 1 - d) ++ chains l k i c ds (j+1)
def merges : Nat→ Nat→ Nat→ List Addr
 | 0,_,_=>[]
 | n+1,k,i=>⟨3,i/2,k,0,2⟩ :: merges n (k+1) (i/2)
def leafTape (p : Position) (l : Layer) (ds : List Nat) :=
 let a:=lengthAt l - 7
 let i:=leafAt p l
 let m:=(ds.drop a).take (midCount l)
 let z:=(ds.drop a).drop (midCount l)
 chains l 0 i 1 (ds.take a) 0 ++ chains l 1 i 3 m a ++ chains l 1 i 3 z (a+midCount l) ++
  [⟨Bills.leafKind l,i,0,0,(if l=3 then m.length else z.length)⟩]
def pathTape (p : Position) (v : CodecValue) (l : Layer) : List Addr :=
 let k:=startHeight p l
 let i:=index p l
 ⟨3,i/2,k,nonce v l,2⟩ :: merges (pathLen p l - 2) (k+1) (i/2)
def schedule (p : Position) (v : CodecValue) (l : Layer) (ds : List Nat) :=
 leafTape p l ds ++ pathTape p v l
theorem stage_kinds (k i j c d t : Nat) :
  (stages k i j c d t).map Addr.kind=List.replicate d k:=by
 induction d generalizing t with
 | zero=>rfl
 | succ n ih=>rw [stages,List.map_cons,ih,List.replicate_succ]
theorem chain_kinds (l : Layer) (k i c : Nat) (ds : List Nat) (j : Nat) :
  (chains l k i c ds j).map Addr.kind=List.replicate ds.sum k:=by
 induction ds generalizing j with
 | nil=>rfl
 | cons d ds ih=>rw [chains,List.map_append,stage_kinds,ih,List.replicate_append_replicate,
   List.sum_cons]
theorem merge_kinds (n k i : Nat) :
  (merges n k i).map Addr.kind=List.replicate n 3:=by
 induction n generalizing k i with
 | zero=>rfl
 | succ n ih=>rw [merges,List.map_cons,ih,List.replicate_succ]
theorem four_layers : ∀ l : Layer,l=0∨l=1∨l=2∨l=3:=by decide +kernel
theorem height (p : Position) (l : Layer) : pathLen p l=Bills.height p l:=by
 rcases four_layers l with rfl|rfl|rfl|rfl
 · change 9 - (if 512 ≤ p.f0.val then 1 else 0)=9
   rw [if_neg (Nat.not_le.mpr p.f0.isLt)]
 · change 10 - (if 960 ≤ p.f1.val then 1 else 0)=10 - (f1 p).val
   unfold f1
   split <;> split <;> first | rfl | omega
 · change 9 - (if 512 ≤ p.f2.val then 1 else 0)=9
   rw [if_neg (Nat.not_le.mpr p.f2.isLt)]
 · change 9 - (if 312 ≤ p.f3.val then 1 else 0)=9 - (f3 p).val
   unfold f3
   split <;> split <;> first | rfl | omega
theorem path_bounds (p : Position) (l : Layer) :
  8 ≤ pathLen p l∧pathLen p l ≤ 10∧startHeight p l ≤ 1:=by
 rw [height]
 rcases four_layers l with rfl|rfl|rfl|rfl <;>
  simp only [Bills.height,startHeight,shorten] <;> split <;> omega
theorem schedule_kinds (p : Position) (v : CodecValue) (l : Layer) (ds : List Nat) :
  (schedule p v l ds).map Addr.kind=Bills.pathKinds p l ds:=by
 have h:=(path_bounds p l).1
 have eq : Bills.height p l - 1=(pathLen p l - 2) + 1:=by rw [←height]; omega
 simp only [schedule,leafTape,pathTape,List.map_append,List.map_cons,List.map_nil,chain_kinds,
  merge_kinds,Bills.pathKinds,eq,List.replicate_succ]
 have z:=congrArg List.sum (List.take_append_drop (midCount l) (ds.drop (lengthAt l - 7)))
 rw [List.sum_append] at z
 simp only [List.append_assoc,List.singleton_append]
 rw [←List.append_assoc (List.replicate (((ds.drop (lengthAt l-7)).take (midCount l)).sum) 1),
  List.replicate_append_replicate,z]
end A156.Frozen.HT
end
section
namespace A156.Frozen.Wire
open R1R2.Wire
open A156.Flow A156.Sampling A156.Window
def chunks (w x : Nat→ Nat) : Nat→ Nat
 | 0=>0
 | j+1=>chunks w x j + 2^(offset w j) * x j
variable {w x : Nat→ Nat}
theorem chunks_lt (n : Nat) (small : ∀ j < n,x j < 2^(w j)) :
  chunks w x n < 2^(offset w n):=by
 induction n with
 | zero=>simp [chunks,offset]
 | succ n ih =>
  rw [chunks,offset,Nat.pow_add,Nat.add_comm]
  have e:=Nat.mul_le_mul_left (2^offset w n) (small n (Nat.lt_succ_self n))
  rw [Nat.mul_succ] at e
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (ih (fun j hj ↦ small j (by omega))) _) e
theorem offset_le : ∀ {j n : Nat},j ≤ n→ offset w j ≤ offset w n:=by
  intro j n eq
  induction eq with
  | refl=>exact Nat.le_refl _
  | step _ ih=>exact Nat.le_trans ih (Nat.le_add_right _ _)
theorem truncate_chunks (n k : Nat) (hk : k ≤ n) (small : ∀ j < k,x j < 2^(w j)) :
  chunks w x n % 2^(offset w k)=chunks w x k:=by
 induction hk with
 | refl=>exact Nat.mod_eq_of_lt (chunks_lt _ small)
 | @step n le ih =>
  have e : 2^(offset w k) ∣ 2^(offset w n):=Nat.pow_dvd_pow _ (offset_le le)
  obtain ⟨d,hd⟩:=e
  rw [chunks,hd,Nat.mul_assoc,Nat.add_mul_mod_self_left,ih]
theorem chunk (n j : Nat) (hj : j < n) (small : ∀ k < n,x k < 2^(w k)) :
  piece w (chunks w x n) j=x j:=by
 unfold piece
 rw [← Nat.mod_mul_right_div_self,← Nat.pow_add,← offset.eq_2 w j,
  truncate_chunks n _ hj (fun k hk ↦ small k (Nat.lt_of_lt_of_le hk hj)),
  chunks.eq_2 w x j,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
  Nat.div_eq_of_lt (chunks_lt j (fun k hk ↦ small k (by omega))),Nat.zero_add]
end A156.Frozen.Wire
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Trace A156.Paid A156.Window A156.Sampling A156.Detach
open A156.Codec (CodecValue)
variable (p : Position) (l : Layer) (h : World) (v : CodecValue)
def Form (k c : Nat) (mk : Nat→ Nat→ Node→ Query) :=
 ∀ j t x,∃ ns : List Node,
  mk j t x=pack p l ⟨k,leafAt p l,j,t,c⟩ ns∧ns.length=c
theorem stage_order (k c : Nat) (mk : Nat→ Nat→ Node→ Query)
  (f : Form p l k c mk) (j n t : Nat) (x : Node) :
  Ordered p l (play h (chain (mk j) n t x)).1 (stages k (leafAt p l) j c n t):=by
 induction n generalizing t x with
 | zero=>exact .nil
 | succ n ih =>
  obtain ⟨ns,eq,len⟩:=f j t x
  rw [chain,play,stages,eq]
  exact .cons _ ns _ len (ih _ _)
theorem suffix_order (k c : Nat) (mk : Nat→ Nat→ Node→ Query)
  (f : Form p l k c mk) (ds : List Nat) (j : Nat) :
  Ordered p l (play h (suffixes v l mk ds j)).1 (chains l k (leafAt p l) c ds j) ∧
  (play h (suffixes v l mk ds j)).2.length=ds.length:=by
 induction ds generalizing j with
 | nil=>exact ⟨.nil,rfl⟩
 | cons d ds ih =>
  simp only [suffixes,play_link,play,chains,List.append_nil,List.length_cons]
  refine ⟨?_,congrArg Nat.succ (ih (j+1)).2⟩
  exact (stage_order p l h k c mk f j _ _ _).append (ih _).1
theorem basic_form : Form p l 0 1 (basic p l) :=
 fun _ _ x=>⟨[x],rfl,rfl⟩
theorem folded_form (es : List Node) : Form p l 1 3 (folded p l es):=by
 intro j i x
 let m:=2*((alphabet l - 1 - 1 - i)%((lengthAt l - 7+1)/2))
 exact ⟨[x,es.getD m 0,es.getD (m+1) 0],rfl,rfl⟩
theorem phased_form (es ms : List Node) : Form p l 1 3 (phased p l es ms):=by
 intro j i x
 let z:=endPair l es ms i
 exact ⟨[x,z.1,z.2],rfl,rfl⟩
theorem leaf_order (ds : List Nat) :
  Ordered p l (play h (leaf p v l ds)).1 (leafTape p l ds):=by
 let a:=lengthAt l - 7
 let m:=(ds.drop a).take (midCount l)
 let z:=(ds.drop a).drop (midCount l)
 have c:=suffix_order p l h v 0 1 _ (basic_form p l) (ds.take a) 0
 let es:=(play h (suffixes v l (basic p l) (ds.take a) 0)).2
 have d:=suffix_order p l h v 1 3 _ (folded_form p l es) m a
 let ms:=(play h (suffixes v l (folded p l es) m a)).2
 have e:=suffix_order p l h v 1 3 _ (phased_form p l es ms) z (a+midCount l)
 let zs:=(play h (suffixes v l (phased p l es ms) z (a+midCount l))).2
 let ts:=if l=3 then ms else zs
 have len : ts.length=(if l=3 then m.length else z.length):=by
   unfold ts; split; exact d.2; exact e.2
 simp only [leaf,play_link,leafTape,List.append_assoc]
 refine c.1.append (Ordered.append d.1 (Ordered.append e.1 ?_))
 exact .cons ⟨Bills.leafKind l,leafAt p l,0,0,_⟩ ts (h (compress p l ts)) len .nil
theorem climb_order (n j k i : Nat) (x : Node) :
  Ordered p l (play h (climb p v l n j k i x)).1 (merges n k i):=by
 induction n generalizing j k i x with
 | zero=>exact .nil
 | succ n ih =>
  simp only [climb,play,merges]
  let pair:=Fts.orient i x (Fts.sibAt p v (laySlot p l+j) x)
  exact .cons ⟨3,i/2,k,0,2⟩ [pair.1,pair.2] _ rfl
   (ih (j+1) (k+1) (i/2) (project 120 (h (branch p l (i/2) k 0 pair))))
theorem path_order (first : Node) (top : Nat) (x : Node) :
  Ordered p l (play h (path p v l first top x)).1 (pathTape p v l):=by
 simp only [path,play,play_link,List.append_nil,pathTape]
 let pair:=Fts.orient (index p l) x first
 let z:=project 120 (h (branch p l (index p l/2) (startHeight p l) (nonce v l) pair))
 exact .cons ⟨3,index p l/2,startHeight p l,nonce v l,2⟩ [pair.1,pair.2] _ rfl
  (climb_order p l h v (pathLen p l-2) 0 (startHeight p l+1) (index p l/2) z)
theorem recover_order (ds : List Nat) (first : Node) (top : Nat) :
  Ordered p l (play h (recover p v l ds first top)).1 (schedule p v l ds):=by
 rw [recover,play_link,schedule]
 exact (leaf_order p l h v ds).append (path_order p l h v first top _)
theorem recover_shape (ds : List Nat) (first : Node) (top : Nat) :
  Bills.Emits (play h (recover p v l ds first top)).1 (Bills.pathKinds p l ds):=by
 rw [← schedule_kinds p v l ds]
 exact (recover_order p l h v ds first top).emits
theorem recover_core (ds : List Nat) (first : Node) (top : Nat) :
  Reads Core (recover p v l ds first top) :=
 fun g=>(recover_order p l g v ds first top).reads
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Trace A156.Window A156.Sampling
open A156.Codec (CodecValue)
open Route156 (Flag)
theorem chain_layout :
  base 0=46∧base 0 + lengthAt 0=base 1 ∧
  base 1 + lengthAt 1=base 2∧base 2 + lengthAt 2=base 3 ∧
  base 3 + lengthAt 3=132 ∧
  ∀ l,7 ≤ lengthAt l∧base l + lengthAt l ≤ 132∧alphabet l ≤ 56:=by
 decide +kernel
theorem chain_in_range (l : Layer) {j : Nat} (hj : j < lengthAt l) : base l + j < 132:=by
  have:=(chain_layout.2.2.2.2.2 l).2.1
  omega
theorem nonce_lt (v : CodecValue) (l : Layer) : nonce v l < R l.val:=by
 rcases four_layers l with rfl|rfl|rfl|rfl
 · exact v.nonces.n0.isLt
 · exact v.nonces.n1.isLt
 · exact v.nonces.n2.isLt
 · exact v.nonces.n3.isLt
def len (s t : Flag) : Layer→ Nat
 | 0=>9 | 1=>10 - s.val | 2=>9 | _=>9 - t.val
def wid (s t : Flag) (l : Layer):=len s t l - 1 - (if l=3 then 1 else 0)
def off (s t : Flag) : Layer→ Nat
 | 0=>4+s.val+t.val
 | 1=>4+s.val+t.val + wid s t 0
 | 2=>4+s.val+t.val + wid s t 0 + wid s t 1
 | _=>4+s.val+t.val + wid s t 0 + wid s t 1 + wid s t 2
theorem slot_geometry : ∀ s t : Flag,
  off s t 0=4+s.val+t.val ∧
  off s t 0 + wid s t 0=off s t 1∧off s t 1 + wid s t 1=off s t 2 ∧
  off s t 2 + wid s t 2=off s t 3∧off s t 3 + wid s t 3=36 ∧
  ∀ l,off s t l + wid s t l ≤ 36∧wid s t l ≤ 9 ∧
  ∀ j : Fin 9,j.val < wid s t l→
   Route156.matched s t (off s t l + j.val) =
    (if j.val=0 then 0 else mBit l.val (len s t l - (j.val + 1))):=by
 decide +kernel
theorem height_eq (p : Position) (l : Layer) : pathLen p l=len (f1 p) (f3 p) l:=by
 rw [height]
 rcases four_layers l with rfl|rfl|rfl|rfl <;> rfl
theorem width_eq (p : Position) (l : Layer) : width p l=wid (f1 p) (f3 p) l:=by
 rw [width,height_eq]
 rfl
theorem slot_eq (p : Position) (l : Layer) : laySlot p l=off (f1 p) (f3 p) l:=by
 rcases four_layers l with rfl|rfl|rfl|rfl <;>
  simp only [laySlot,off,Fts.uLog,width_eq]
theorem slot_spec (p : Position) (l : Layer) (j : Nat) (hj : j < width p l) :
  laySlot p l + j < 36 ∧
  Route156.matched (f1 p) (f3 p) (laySlot p l + j) =
   (if j=0 then 0 else mBit l.val (pathLen p l - (j+1))):=by
 rw [slot_eq,height_eq]
 rw [width_eq] at hj
 obtain ⟨h,b,f⟩:=(slot_geometry (f1 p) (f3 p)).2.2.2.2.2 l
 exact ⟨by omega,f ⟨j,by omega⟩ hj⟩
theorem pair_splice (x y : Node)
  (small : y.toNat < 152 * 2^120) (same : y.toNat % 2^19=x.toNat % 2^19) :
  topJoin (y.toNat/2^19) x=y :=
 BitVec.eq_of_toNat_eq (Route156.top_roundtrip y.toNat x.toNat small same).2
theorem key_bits : mBit 3 1=19:=rfl
end A156.Frozen.HT
end
section
namespace A156.Frozen.Wire
open A156.Flow A156.Sampling A156.Window A156.Trace A156.Paid
open A156.Codec (Split CodecValue Slot)
open Route156 (matched sent)
def small (r : Nat) (hr : 0 < r) (n : Nat) : Fin r:=⟨n % r,Nat.mod_lt _ hr⟩
theorem small_val {r n : Nat} {hr : 0 < r} (h : n < r) : (small r hr n).val=n :=
  Nat.mod_eq_of_lt h
def rowAt (o : Openings) (l : Layer):=o.layers.getD l.val default
def first (o : Openings) (l : Layer):=(rowAt o l).siblings.getD 0 0
def last (o : Openings):=(rowAt o 3).siblings.getLastD 0
def tail (o : Openings) (l : Layer) :=
 let rest:=(rowAt o l).siblings.drop 1
 if l=3 then rest.dropLast else rest
def sentNodes (o : Openings) :=
 o.fts.siblings ++ tail o 0 ++ tail o 1 ++ tail o 2 ++ tail o 3
def pathNode (o : Openings) (j : Nat) : Node:=(sentNodes o).getD j 0
def chainNode (o : Openings) (i : Nat) : Node:=(joinedChains o).getD i 0
def b (p : Position):=matched (f1 p) (f3 p)
def width (p : Position):=sent (f1 p) (f3 p)
def middle (p : Position) (o : Openings) (j : Nat) :=
 (pathNode o j).toNat % 2^120 / 2^(b p j)
def stream (p : Position) (o : Openings) :=
 BitVec.ofNat 4126 (chunks (width p) (middle p o) 36)
def source (o : Openings) : Slot→ Nat
 | .top=>(last o).toNat / 2^19
 | .layer0=>(first o 0).toNat
 | .layer1=>(first o 1).toNat
 | .layer2=>(first o 2).toNat
 | .layer3=>(first o 3).toNat
theorem cap_pos (s : Slot) : 0 < Codec.cap s:=by cases s <;> decide +kernel
def value (r : Salt) (d : Draw) (o : Openings) : CodecValue where
 salt:=r.toFin
 chain i:=Split.fromFin (small _ (by decide +kernel) (chainNode o i.val).toNat)
 stream:=stream d.pos o
 matched j:=small _ (by decide) ((pathNode o j.val).toNat / 2^120)
 nonces :=
   ⟨small _ (by decide) (rowAt o 0).nonce,small _ (by decide) (rowAt o 1).nonce,
    small _ (by decide) (rowAt o 2).nonce,small _ (by decide) (rowAt o 3).nonce,
    small _ (by decide) o.fts.nonce⟩
 quot s:=(Codec.strip s (small _ (cap_pos s) (source o s))).1
def pack : Packer:=fun r d o ↦ ⟨value r d o,rfl⟩
theorem reads_pack (r : Salt) (d : Draw) (o : Openings) :
  Codec.decodeBytes (Codec.encodeBytes (pack r d o).val)=some (value r d o) :=
 Codec.decode_encode_bytes _
end A156.Frozen.Wire
end
section
namespace A156.Frozen.Wire
open A156.Flow A156.Sampling A156.Window A156.Paid
open Route156 (matched sent)
open R1R2.Wire (offset piece)
variable (r : Salt) (d : Draw) (o : Openings) (p : Position)
theorem matched_le {j : Nat} (h : j < 36) : b p j ≤ 9 :=
  (Route156.shape (f1 p) (f3 p)).2.2 ⟨j,h⟩
theorem middle_lt (j : Nat) (hj : j < 36) :
  middle p o j < 2^width p j:=by
 have a:=matched_le p hj
 have eq : b p j + width p j=120:=by
  change b p j + (120 - b p j)=120
  omega
 apply Nat.div_lt_of_lt_mul
 rw [← Nat.pow_add,eq]
 exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem stream_nat :
  (stream p o).toNat=chunks (width p) (middle p o) 36:=by
 unfold stream
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
 have size : offset (width p) 36=4126:=(Route156.shape (f1 p) (f3 p)).2.1
 rw [← size]
 exact chunks_lt _ (middle_lt o p)
theorem extract {j : Nat} (hj : j < 36) :
    ((stream p o).extractLsb' (offset (width p) j) (width p j)).toNat = middle p o j := by
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,stream_nat]
  exact chunk 36 j hj (middle_lt o p)
theorem chainAt {i : Nat} (hi : i < 132)
    (bound : (chainNode o i).toNat < 152*2^121) :
    Fts.chainAt (value r d o) i=chainNode o i:=by
  rw [Fts.chainAt,dif_pos hi]
  apply BitVec.eq_of_toNat_eq
  rw [(Fts.chainNode_toNat _ _).1]
  have ok : (chainNode o i).toNat < 2^121*152:=by omega
  exact (Codec.Split.fromFin_value _).trans (small_val ok)
theorem high {j : Nat} (hj : j < 36)
    (bound : (pathNode o j).toNat < 152*2^120) :
    Fts.matchedHigh (value r d o) j=(pathNode o j).toNat / 2^120:=by
  rw [Fts.matchedHigh,dif_pos hj]
  exact small_val (r:=152) (hr:=by decide) (Nat.div_lt_of_lt_mul (by omega))
theorem merge (x cur : Node) {k : Nat} (hk : k ≤ 120)
    (e : agree k cur x=true) :
    BitVec.ofNat 129 (x.toNat / 2^120 * 2^120 + x.toNat % 2^120 / 2^k * 2^k +
       cur.toNat % 2^k)=x:=by
  have mid : cur.toNat % 2^k=x.toNat % 2^120 % 2^k:=by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]
    exact beq_iff_eq.mp e
  rw [mid,Nat.add_assoc,Nat.div_add_mod',Nat.div_add_mod',BitVec.ofNat_toNat,BitVec.setWidth_eq]
theorem sibAt {j : Nat} (hj : j < 36) (cur : Node)
    (bound : (pathNode o j).toNat < 152*2^120)
    (e : agree (b d.pos j) cur (pathNode o j)=true) :
    Fts.sibAt d.pos (value r d o) j cur=pathNode o j:=by
  change BitVec.ofNat 129 (Fts.matchedHigh (value r d o) j * 2^120 +
    ((stream d.pos o).extractLsb' (offset (width d.pos) j) (width d.pos j)).toNat *
      2^b d.pos j + cur.toNat % 2^b d.pos j)=_
  rw [high r d o hj bound,extract o d.pos hj]
  exact merge _ _ (Nat.le_trans (matched_le d.pos hj) (by decide)) e
end A156.Frozen.Wire
end
section
namespace A156.Frozen.Wire
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace
open A156.Codec (Slot)
variable (r : Salt) (d : Draw) (o : Openings)
theorem layer_nonce (l : Layer) (h : (rowAt o l).nonce < R l.val) :
  HT.nonce (value r d o) l=(rowAt o l).nonce:=by
 rcases HT.four_layers l with rfl|rfl|rfl|rfl <;> exact Nat.mod_eq_of_lt h
theorem owner_nonce (h : o.fts.nonce < R 4) :
  (value r d o).nonces.n4.val=o.fts.nonce:=Nat.mod_eq_of_lt h
theorem layer_source (l : Layer) : source o (layerSlot l)=(first o l).toNat:=by
 rcases HT.four_layers l with rfl|rfl|rfl|rfl <;> rfl
theorem layer_cap (l : Layer) : Codec.cap (layerSlot l)=152*2^120:=by
 rcases HT.four_layers l with rfl|rfl|rfl|rfl <;> rfl
theorem joinAt_source (s : Slot) (h : source o s < Codec.cap s) :
  joinAt (value r d o) s (source o s % Codec.carryRad s)=source o s:=by
 let v:=small _ (cap_pos s) (source o s)
 have e : v.val=source o s:=Nat.mod_eq_of_lt h
 have j:=Codec.join_strip_all s v
 unfold Codec.join at j
 change ((Codec.strip s v).1.value * Codec.carryRad s + v.val % Codec.carryRad s)=v.val at j
 rw [e] at j
 exact j
theorem joined_layer (l : Layer) (z : Answer)
   (smallNode : (first o l).toNat < 152*2^120)
   (take : judge l (first o l) z = .take) :
   validLayer (value r d o) l z ∧
   BitVec.ofNat 129 (joinAt (value r d o) (layerSlot l) (grant l z))=first o l:=by
 obtain ⟨below',hi,fold,_⟩:=take_good l _ z take
 have h:=joinAt_source r d o (layerSlot l) (by rw [layer_cap,layer_source]; exact smallNode)
 rw [layer_source,← hi] at h
 refine ⟨⟨below',fold,?_⟩,?_⟩
 · rw [h,layer_cap]
   exact smallNode
 · rw [h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
theorem joined_top (z : Answer) (cut : cutOK z)
  (highBound : (last o).toNat < 152*2^120)
  (same : (carry z).val=(last o).toNat / 2^19 % Codec.carryRad .top) :
  validTop (value r d o) z ∧
  joinAt (value r d o) .top (carry z).val=(last o).toNat / 2^19 ∧
  ∀ cur,agree 19 cur (last o)=true→
   HT.topJoin (joinAt (value r d o) .top (carry z).val) cur=last o:=by
 have bound : source o .top < Codec.cap .top:=by
  change (last o).toNat / 2^19 < 152*2^101
  omega
 have eq:=joinAt_source r d o .top bound
 change (carry z).val=source o .top % Codec.carryRad .top at same
 rw [← same] at eq
 refine ⟨⟨cut,eq.symm ▸ bound,pad_exact ..⟩,eq,?_⟩
 intro cur h
 rw [eq]
 exact HT.pair_splice cur _ highBound (beq_iff_eq.mp h).symm
end A156.Frozen.Wire
end
section
namespace A156.Frozen.Wire
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace
def sequence (header : Nodes) (g : Layer→ Nodes) :=
 header ++ g 0 ++ g 1 ++ g 2 ++ g 3
def start (header : Nat) (size : Layer→ Nat) : Layer→ Nat
 | 0=>header
 | 1=>header + size 0
 | 2=>header + size 0 + size 1
 | _=>header + size 0 + size 1 + size 2
theorem in_middle (a b c : Nodes) {j k : Nat} (atK : a.length=k) (hj : j < b.length) :
    (a ++ b ++ c).getD (k+j) 0=b.getD j 0:=by
  subst k
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left
    (by rw [List.length_append]; omega : a.length + j < (a ++ b).length),
    List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rfl
theorem in_head (header : Nodes) (g : Layer→ Nodes) {j : Nat} (hj : j < header.length) :
    (sequence header g).getD j 0=header.getD j 0:=by
  simp only [sequence,List.append_assoc,List.getD_eq_getElem?_getD,
    List.getElem?_append_left hj]
theorem in_row (header : Nodes) (g : Layer→ Nodes) (l : Layer) {j : Nat}
    (hj : j < (g l).length) :
    (sequence header g).getD (start header.length (fun t ↦ (g t).length) l + j) 0 =
      (g l).getD j 0:=by
  rcases HT.four_layers l with rfl|rfl|rfl|rfl
  · simpa only [sequence,start,List.append_assoc] using
      in_middle header (g 0) (g 1 ++ g 2 ++ g 3) rfl hj
  · simpa only [sequence,start,List.append_assoc,List.length_append] using
      in_middle (header ++ g 0) (g 1) (g 2 ++ g 3) rfl hj
  · simpa only [sequence,start,List.length_append] using
      in_middle (header ++ g 0 ++ g 1) (g 2) (g 3) rfl hj
  · simpa only [sequence,start,List.length_append,List.append_nil] using
      in_middle (header ++ g 0 ++ g 1 ++ g 2) (g 3) [] rfl hj
def chains (o : Openings) (l : Layer):=(rowAt o l).chains
structure ChainShape (o : Openings) : Prop where
 rows : o.layers.length=4
 header : o.fts.chains.length=46
 layers : ∀ l,(chains o l).length=lengthAt l
theorem real_chains (pick : Pick) (d : Draw) (t : Top) (xs : List Selected) (row : Row) :
  ChainShape (complete pick d (body d t xs row)):=by
 refine ⟨rfl,fts_count d _,?_⟩
 intro l
 rcases HT.four_layers l with rfl|rfl|rfl|rfl <;> rfl
variable {o : Openings} {p : Position}
private theorem decomp {xs : List Opening} {n : Nat} (h : xs.length=n+1) :
    ∃ x ys,xs=x::ys∧ys.length=n:=by
  cases xs with
  | nil=>contradiction
  | cons x ys=>exact ⟨x,ys,rfl,Nat.succ.inj h⟩
theorem joined (shape : ChainShape o) :
  joinedChains o=sequence o.fts.chains (chains o):=by
 have h:=shape.rows
 obtain ⟨a,as,v,h⟩:=decomp (n:=3) h
 obtain ⟨b,bs,u,h⟩:=decomp (n:=2) h
 obtain ⟨c,cs,s,h⟩:=decomp (n:=1) h
 obtain ⟨d,ds,t,h⟩:=decomp (n:=0) h
 have w:=List.eq_nil_of_length_eq_zero h
 simp only [joinedChains,sequence,chains,rowAt,v,u,s,t,w,List.flatMap_cons,
  List.flatMap_nil,List.append_nil,List.append_assoc]
 rfl
theorem base_eq (l : Layer) : start 46 lengthAt l=HT.base l:=by
 rcases HT.four_layers l with rfl|rfl|rfl|rfl <;> rfl
theorem layer_chain (h : ChainShape o) (l : Layer) {i : Nat} (hi : i < lengthAt l) :
    chainNode o (HT.base l + i)=(rowAt o l).chains.getD i 0:=by
  rw [chainNode,joined h]
  have e:=in_row o.fts.chains (chains o) l (j:=i) (by rw [h.layers]; exact hi)
  rw [h.header,funext h.layers,base_eq] at e
  exact e
theorem read_layer_chain (r : Salt) (d : Draw) (h : ChainShape o)
  (l : Layer) {i : Nat} (hi : i < lengthAt l)
  (bound : ((rowAt o l).chains.getD i 0).toNat < 152*2^121) :
  Fts.chainAt (value r d o) (HT.base l + i)=(rowAt o l).chains.getD i 0:=by
 have e:=layer_chain h l hi
 rw [← e] at bound ⊢
 exact chainAt r d o (HT.chain_in_range l hi) bound
structure PathShape (p : Position) (o : Openings) : Prop where
 header : o.fts.siblings.length=Fts.uLog p
 layers : ∀ l,(rowAt o l).siblings.length=HT.pathLen p l
theorem tail_length (h : PathShape p o) (l : Layer) : (tail o l).length=HT.width p l:=by
 unfold tail HT.width
 split <;> simp only [List.length_dropLast,List.length_drop,h.layers,Nat.sub_zero]
theorem layer_start (p : Position) (l : Layer) :
  start (Fts.uLog p) (HT.width p) l=HT.laySlot p l:=by
 rcases HT.four_layers l with rfl|rfl|rfl|rfl <;> rfl
theorem slots (h : PathShape p o) : (sentNodes o).length=36:=by
 simp only [sentNodes,List.length_append,h.header,tail_length h]
 change HT.laySlot p 3 + HT.width p 3=36
 rw [HT.slot_eq,HT.width_eq]
 exact (HT.slot_geometry (f1 p) (f3 p)).2.2.2.2.1
theorem tail_node (h : PathShape p o) (l : Layer) {i : Nat} (hi : i < HT.width p l) :
    (tail o l).getD i 0=(rowAt o l).siblings.getD (i+1) 0:=by
  rw [tail,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  split
  · rename_i e
    rw [List.dropLast_eq_take,List.getElem?_take_of_lt,List.getElem?_drop,Nat.add_comm]
    rw [List.length_drop,h.layers]
    simpa only [HT.width,if_pos e] using hi
  · rw [List.getElem?_drop,Nat.add_comm]
theorem path_at (h : PathShape p o) (l : Layer) {i : Nat} (hi : i < HT.width p l) :
    pathNode o (HT.laySlot p l + i)=(rowAt o l).siblings.getD (i+1) 0:=by
  have e:=in_row o.fts.siblings (tail o) l (j:=i) (by rw [tail_length h]; exact hi)
  rw [h.header,funext (tail_length h),layer_start,tail_node h l hi] at e
  exact e
theorem read_layer (r : Salt) (d : Draw) (h : PathShape d.pos o) (l : Layer)
  {i : Nat} (hi : i < HT.width d.pos l) (cur : Node)
  (bound : ((rowAt o l).siblings.getD (i+1) 0).toNat < 152*2^120)
  (agreeAt : agree (if i=0 then 0 else mBit l.val (HT.pathLen d.pos l - (i+1)))
   cur ((rowAt o l).siblings.getD (i+1) 0)=true) :
  Fts.sibAt d.pos (value r d o) (HT.laySlot d.pos l + i) cur =
   (rowAt o l).siblings.getD (i+1) 0:=by
 obtain ⟨n,f⟩:=HT.slot_spec d.pos l i hi
 have e:=path_at h l hi
 rw [← e]
 apply sibAt r d o n cur (e.symm ▸ bound)
 rw [b,f,e]
 exact agreeAt
end A156.Frozen.Wire
end
section
namespace A156.Frozen.Wire
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace
open A156.Codec (CodecValue)
variable (h : World) (sk : Secret) (m : Message)
attribute [local irreducible] retained table signFull generate attempt stage search signer
 upper body complete value Codec.encode Codec.decode Frozen.finish
theorem past_stage {M : Type} (s : Signer M) (k : Key) (t : Top) (d : Draw)
    (l : Layer) (x : M) (next : M→ Job (Nat ⊕ CodecValue)) (v : CodecValue)
    (win : (play h (stage s k t d l x next)).2 = .inr v) :
    ∃ y,(play h (next y)).2 = .inr v:=by
  unfold stage at win
  rw [link_result,link_result] at win
  split at win
  · contradiction
  · rw [ask_result] at win
    exact ⟨_,win⟩
theorem finishing (pick : Pick) (k : Key) (rs : Nodes) (t : Top)
  (r : Salt) (d : Draw) (v : CodecValue)
  (win : (play h (attempt (signer (renderWith pack pick)) k rs t r d)).2 = .inr v) :
  ∃ xs : List Selected,v=value r d
   (complete pick d (body d t xs (eval h (upper k d.pos.f3.val)))):=by
 unfold attempt at win
 obtain ⟨x,w⟩:=past_stage h _ _ _ _ _ _ _ _ win
 obtain ⟨y,w⟩:=past_stage h _ _ _ _ _ _ _ _ w
 obtain ⟨z,w⟩:=past_stage h _ _ _ _ _ _ _ _ w
 obtain ⟨a,w⟩:=past_stage h _ _ _ _ _ _ _ _ w
 rw [link_result,done_result,Sum.inr.injEq] at w
 refine ⟨a.saved,w.symm.trans ?_⟩
 unfold signer
 change (eval h (Frozen.finish (renderWith pack pick) k t r d a)).val=_
 rw [Frozen.finish,eval_bind,eval_pure]
 rfl
def raw (pick : Pick) (rs : Nodes) (d : Draw) (xs : List Selected) : Openings :=
 complete pick d (body d (projectTop rs pick) xs
  (eval h (upper (seedOf sk) d.pos.f3.val)))
theorem issued (sig : Signature)
  (win : (play h (signFull pack sk m)).2=some sig) :
  ∃ (rs : Nodes) (pick : Pick) (r : Salt) (z : Answer) (xs : List Selected),
   let d:=readDraw z
   let t:=projectTop rs pick
   let o:=raw h sk pick rs d xs
   let v:=value r d o
   (play h (retained (seedOf sk))).2=(rs,some pick) ∧
   First h (keep (gates h (seedOf sk) t)) t.target m
    (saltOf (h (secretMsg (prfOf sk) m))) 0 (2^26) (r,z,v) ∧
   z=h (hashMsg r m)∧matchesTarget t.target z ∧
   (play h (attempt (signer (renderWith pack pick)) (seedOf sk) rs t r d)).2 = .inr v ∧
   ChainShape o∧Codec.encode v=sig∧Codec.encodeBytes v=Codec.emit sig:=by
 cases top : (play h (retained (seedOf sk))).2 with
 | mk rs pt =>
  cases pt with
  | none =>
   rw [top_miss pack sk h m (by rw [top])] at win
   contradiction
  | some pick =>
   let t:=projectTop rs pick
   let render:=renderWith pack pick
   have eq : chosen pack sk h=render:=by
    rw [chosen,top]
    rfl
   rw [sign_eq,eq] at win
   have found : (play h (table (signer render) (seedOf sk))).2=(rs,some t):=by
    rw [table_eq,top]
    rfl
   obtain ⟨⟨r,z,v⟩,fst,decoded,_,att⟩ :=
    signed (signer render) h sk m rs t (2^26) _ sig found (agrees render h _ _ rs) win
   obtain ⟨xs,finish⟩:=finishing h pick _ rs t r (readDraw z) v att
   subst v
   have hz : z=h (hashMsg r m)∧matchesTarget t.target z:=by
    obtain ⟨i,_,_,e,a,pass,_⟩:=fst
    change r=_ at e
    rw [e]
    exact ⟨a,((matches_pass _ _ _).mp pass).2⟩
   have bytes:=Codec.encode_decode decoded
   exact ⟨rs,pick,r,z,xs,rfl,fst,hz.1,hz.2,att,
    real_chains _ _ _ _ _,bytes,congrArg Codec.emit bytes⟩
theorem emitted (sig : Signature)
   (win : (play h (signFull pack sk m)).2=some sig) :
   (Codec.emit sig).length=2746 ∧
   ∃ v,Codec.decodeBytes (Codec.emit sig)=some v∧Codec.encode v=sig ∧
     Codec.encodeBytes v=Codec.emit sig:=by
 obtain ⟨rs,pick,r,z,xs,_,_,_,_,_,_,eq,bytes⟩:=issued h sk m sig win
 exact ⟨by rw [← bytes]; exact Codec.length_encodeBytes _,
   _,Codec.accepted_bytes.mpr bytes,eq,bytes⟩
theorem inspect_eq (u : Verifier) (pk : Key) (sig : Signature) :
  inspectBytes u pk m (Codec.emit sig)=verify u pk m sig:=by
 have len : (Codec.emit sig).length=2746:=Codec.octets_length _ _
 rw [inspectBytes,Codec.decodeBytes,if_pos len,Codec.load_emit,verify]
theorem canonical (u : Verifier) (pk : Key) (bs : List UInt8)
   (accept : (play h (inspectBytes u pk m bs)).2=true) :
   bs.length=2746 ∧ ∃ v,Codec.decodeBytes bs=some v∧Codec.encodeBytes v=bs ∧
     ∀ ys,Codec.decodeBytes ys=some v→ ys=bs:=by
 cases e : Codec.decodeBytes bs with
 | none =>
   rw [inspectBytes,e,check,done_result] at accept
   contradiction
 | some v =>
   have enc:=Codec.encode_decode_bytes e
   exact ⟨by rw [← enc]; exact Codec.length_encodeBytes v,
     v,rfl,enc,fun ys hy ↦ (Codec.encode_decode_bytes hy).symm.trans enc⟩
end A156.Frozen.Wire
end
section
namespace A156.Frozen.Wire
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace
open A156.Codec (CodecValue)
theorem accepted_bytes (h : World) (pk : Key) (m : Message) (bs : List UInt8)
  (ok : (play h (inspectBytes verifier pk m bs)).2=true) :
  bs.length=2746 ∧ ∃ v a b c d final,
   Codec.decodeBytes bs=some v∧Codec.encodeBytes v=bs ∧
   Flow.joined h m v a b c d∧pkOf (h (rootKey final))=pk ∧
   ∀ ys,Codec.decodeBytes ys=some v→ ys=bs:=by
 obtain ⟨size,v,dec,enc,uniq⟩:=canonical h m verifier pk bs ok
 have run : (play h (verify verifier pk m (Codec.encode v))).2=true:=by
  rw [← inspect_eq]
  change (play h (inspectBytes verifier pk m (Codec.encodeBytes v))).2=true
  rw [enc]
  exact ok
 obtain ⟨w,a,b,c,d,fin,matchW,valid,root⟩:=verify_joins _ _ _ _ _ run
 rw [Codec.decode_encode,Option.some.injEq] at matchW
 subst w
 exact ⟨size,v,a,b,c,d,fin,dec,enc,valid,root,uniq⟩
end A156.Frozen.Wire
end
section
namespace A156.Frozen
open A156.Flow A156.Window
inductive ValidVT (h : World) (c : Ctx) : Tr→ Nat→ Nat→ VT→ Prop where
 | low {r k i n : Nat} {x : Node}
     (nonce : n < r)
     (value : x=eval h (c.ask k i n (c.lv k i).1 (c.lv k i).2)) :
     ValidVT h c (.tip r) k i (.low x n)
 | up {b cap k i : Nat} {l r : Tr} {x : Node} {a d : VT}
     (left : ValidVT h c l (k-1) (2*i) a)
     (right : ValidVT h c r (k-1) (2*i+1) d)
     (same : agree b a.val d.val=true)
     (value : x=eval h (c.ask k i 0 a.val d.val)) :
     ValidVT h c (.join b cap l r) k i (.up x a d)
def ValidPick (h : World) (c : Ctx) : Tr→ Nat→ Nat→ Pick→ Prop
 | .tip _,_,_,_=>False
 | .join b _ l r,k,i,p =>
  ValidVT h c l (k-1) (2*i) p.1∧ValidVT h c r (k-1) (2*i+1) p.2 ∧
   agree b p.1.val p.2.val=true
theorem ValidPick.up {h : World} {c : Ctx} {t : Tr} {k i : Nat} {p : Pick} {x : Node}
    (good : ValidPick h c t k i p) (eq : x=eval h (c.ask k i 0 p.1.val p.2.val)) :
    ValidVT h c t k i (.up x p.1 p.2):=by
  cases t with
  | tip _=>simp [ValidPick] at good
  | join _ _ _ _=>exact .up good.1 good.2.1 good.2.2 eq
end A156.Frozen
end
section
namespace A156.Frozen
open A156.Flow A156.Trace A156.Paid A156.Window A156.Sampling A156.Detach
open A156.Codec (CodecValue)
theorem verifier_contract : Bills.Contract .exact verifier:=by
 constructor
 · intro d v h
   have eq : Bills.ftsPrice d.pos=542 + Fts.uLog d.pos:=by
     have hu:=Fts.uLog_bounds d.pos
     unfold Bills.ftsPrice Fts.uLog at *
     omega
   rw [eq]
   exact Fts.fts_exact_cost d v h
 · intro p v top l z _ _ h
   have e:=HT.recover_shape p l h v (unrank l (rank l z))
     (BitVec.ofNat 129 (joinAt v (layerSlot l) (grant l z))) top
   have prices:=Bills.emits_counts e
   obtain ⟨n,b⟩:=Bills.recovery_kinds p l z
   rw [b,n] at prices
   exact prices
theorem verify_cost (h : World) (pk : Key) (m : Message) (sig : Signature) :
  let log:=(play h (verify verifier pk m sig)).1
  log.length ≤ 2251∧blocks log ≤ 2252 :=
 Bills.all_inputs verifier_contract h pk m sig
theorem accepted_cost (h : World) (pk : Key) (m : Message) (sig : Signature)
  (ok : (play h (verify verifier pk m sig)).2=true) :
  let log:=(play h (verify verifier pk m sig)).1
  log.length=2251∧blocks log=2252 :=
 Bills.accepted_exact verifier_contract h pk m sig ok
theorem layer_safe (v : CodecValue) (p : Position) (top : Nat) (l : Layer)
   (pair : Pair) (next : Pair→ Job Bool) (safe : ∀ x,Reads NoPrf (next x)) :
   Reads NoPrf (layer verifier v p top l pair next):=by
 unfold layer
 apply read_ask
 · exact fun k m=>tag_ne (wots_tag ..) (secret_tag k m) (by decide)
 intro z
 split
 · exact read_link (weaker (HT.recover_core p l v _ _ _) (fun _=>core_noPrf)) safe
 exact read_done _
theorem paths_safe (pk : Key) (v : CodecValue) (d : Draw) (top : Nat) :
  Reads NoPrf (paths verifier pk v d top):=by
 unfold paths
 refine read_link (Fts.fts_reads_noPrf d v) (fun _ => ?_)
 refine layer_safe _ _ _ _ _ _ (fun _ => ?_)
 refine layer_safe _ _ _ _ _ _ (fun _ => ?_)
 refine layer_safe _ _ _ _ _ _ (fun _ => ?_)
 refine layer_safe _ _ _ _ _ _ (fun _ => ?_)
 exact read_ask _ _ (core_noPrf (circuit_core ..)) (fun _=>read_done _)
theorem check_safe (pk : Key) (m : Message) (v : Option CodecValue) :
   Reads NoPrf (check verifier pk m v):=by
 cases v with
 | none=>exact read_done _
 | some v =>
   rw [check]
   apply read_ask
   · exact fun k n=>msg_prf _ m n k
   intro a
   split
   · exact paths_safe pk v _ _
   exact read_done _
theorem verify_noPrf (pk : Key) (m : Message) (sig : Signature) :
  Reads NoPrf (verify verifier pk m sig):=check_safe pk m (Codec.decode sig)
end A156.Frozen
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
def Correspond (h : World) (step : Nat→ Node→ CoreJob Node) (mk : Nat→ Node→ Query) :=
 ∀ i x,play h (step i x).run=([(mk i x,h (mk i x))],project 121 (h (mk i x)))
variable {h : World} {step : Nat→ Node→ CoreJob Node} {mk : Nat→ Node→ Query}
theorem run_bind {A B : Type} (h : World) (p : CoreJob A) (k : A→ CoreJob B) :
    play h (p >>= k).run =
      ((play h p.run).1 ++ (play h (k (play h p.run).2).run).1,
       (play h (k (play h p.run).2).run).2) :=
  play_link p.run (fun x=>(k x).run) h
theorem run_pure {A : Type} (h : World) (x : A) :
    play h (pure x : CoreJob A).run=([],x):=rfl
theorem walk_step (co : Correspond h step mk) (n i : Nat) (x : Node) :
  play h (walk step (n+1) i x).run =
   let z:=play h (walk step n (i+1) (project 121 (h (mk i x)))).run
   ((mk i x,h (mk i x))::z.1,⟨z.2.finish,x::z.2.values⟩):=by
 rw [walk,run_bind,co i x]
 simp only [run_bind,run_pure,List.append_nil,List.cons_append,List.nil_append]
theorem walk_whole (co : Correspond h step mk) (n i : Nat) (x : Node) :
  let z:=play h (walk step n i x).run
  z.2.values.getD 0 0=x∧play h (chain mk n i x)=(z.1,z.2.finish):=by
 induction n generalizing i x with
 | zero=>exact ⟨rfl,rfl⟩
 | succ n ih =>
  dsimp only
  rw [walk_step co,chain,play,(ih _ _).2]
  exact ⟨rfl,rfl⟩
theorem walk_cut (co : Correspond h step mk) (a d i : Nat) (x : Node) :
  let z:=play h (walk step (a+d) i x).run
  play h (chain mk d (i+a) (z.2.values.getD a 0))=(z.1.drop a,z.2.finish):=by
 induction a generalizing i x with
 | zero =>
  simp only [Nat.zero_add,Nat.add_zero,List.drop_zero]
  obtain ⟨head,eq⟩:=walk_whole co d i x
  rw [head,eq]
 | succ a ih =>
  dsimp only
  rw [Nat.succ_add,walk_step co,List.getD_cons_succ,List.drop_succ_cons]
  rw [show i + (a+1)=i+1+a by omega]
  exact ih _ _
theorem replay_cut (co : Correspond h step mk) (n d : Nat) (hd : d ≤ n) (x : Node) :
  let a:=walk step n 0 x
  play h (chain mk d (n-d) (opened (eval h a) n d)) =
   ((play h a.run).1.drop (n-d),(eval h a).finish):=by
 have e:=walk_cut co (n-d) d 0 x
 rw [Nat.sub_add_cancel hd,Nat.zero_add] at e
 exact e
theorem head_small (v lf j : Nat) : (start v lf j).toNat < 152 * 2^121:=by
 have q : poly (22*(lf%4)+j+1) 9 v < prime:=by
  rw [poly]
  exact Nat.mod_lt _ (by decide)
 have cap : prime < 152 * 2^121:=by decide +kernel
 unfold start
 rw [BitVec.toNat_ofNat]
 exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_trans q cap)
theorem project_small (a : Answer) : (project 121 a).toNat < 152 * 2^121:=by
 unfold project
 rw [BitVec.toNat_ofNat]
 apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
 have hlo : a.toNat%2^121 < 2^121:=Nat.mod_lt _ (by decide)
 have hhi : (a.toNat/2^128%2^64%152 + 1) * 2^121 ≤ 152 * 2^121 :=
  Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide))
 rw [Nat.add_mul,Nat.one_mul] at hhi
 exact Nat.lt_of_lt_of_le (by rw [Nat.add_comm]; exact Nat.add_lt_add_left hlo _) hhi
theorem opened_small (co : Correspond h step mk) (n i d : Nat) (x : Node)
  (hx : x.toNat < 152 * 2^121) :
  (opened (eval h (walk step n i x)) n d).toNat < 152 * 2^121:=by
 unfold opened eval
 generalize eq : n-d=a
 clear eq
 induction n generalizing i x a with
 | zero =>
  cases a with
  | zero=>exact hx
  | succ a=>simp [walk,run_pure,List.getD]
 | succ n ih =>
  rw [walk_step co]
  cases a with
  | zero=>exact hx
  | succ a=>exact ih _ _ (project_small _) _
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
open A156.Codec (CodecValue)
abbrev Steps:=Nat→ Nat→ Node→ CoreJob Node
def rowsAt (h : World) (l : Layer) (step : Steps) (init : Nat→ Node) (j : Nat) :=
 eval h (walk (step j) (alphabet l - 1) 0 (init j))
variable (h : World) (p : Position) (l : Layer) (c : Nat) (v : CodecValue)
def lowStep (j i : Nat) (x : Node) : CoreJob Node :=
 hash 121 0 l.val (treeAt p l) (leafAt p l) j i [x]
def highStep (es : List Node) (j i : Nat) (x : Node) : CoreJob Node :=
 let w:=alphabet l - 1
 let a:=lengthAt l - 7
 let m:=2*((w-1-i)%((a+1)/2))
 hash 121 1 l.val (treeAt p l) (leafAt p l) j i [x,es.getD m 0,es.getD (m+1) 0]
theorem low_same (j : Nat) : Correspond h (lowStep p l j) (basic p l j) :=
 fun _ _=>rfl
theorem high_same (es : List Node) (j : Nat) :
  Correspond h (highStep p l es j) (folded p l es j) :=
 fun _ _=>rfl
def init (j : Nat):=start c (leafAt p l) j
def lows := (List.range' 0 (lengthAt l - 7)).map (rowsAt h l (lowStep p l) (init p l c))
def lastStep (es ms : List Node) (j i : Nat) (x : Node) : CoreJob Node :=
 let z:=endPair l es ms i
 hash 121 1 l.val (treeAt p l) (leafAt p l) j i [x,z.1,z.2]
theorem last_same (es ms : List Node) (j : Nat) :
  Correspond h (lastStep p l es ms j) (phased p l es ms j) := fun _ _=>rfl
def mids :=
 let es:=(lows h p l c).map History.finish
 (List.range' (lengthAt l - 7) (midCount l)).map (rowsAt h l (highStep p l es) (init p l c))
def ends :=
 let es:=(lows h p l c).map History.finish
 let ms:=(mids h p l c).map History.finish
 (List.range' (lengthAt l - 7 + midCount l) (endCount l)).map
    (rowsAt h l (lastStep p l es ms) (init p l c))
def highs := mids h p l c ++ ends h p l c
def row:=eval h (fullLeaf l (treeAt p l) (leafAt p l) c)
theorem row_eq : row h p l c =
  ⟨project 120 (h (compress p l (if l=3 then (mids h p l c).map History.finish
      else (ends h p l c).map History.finish))), lows h p l c ++ highs h p l c⟩:=by
 simp only [row,fullLeaf,eval_bind,eval_many,eval_pure]
 rfl
theorem range_entry {A : Type} (f : Nat→ A) (n i j : Nat) (hj : j < n) (z : A) :
    ((List.range' i n).map f).getD j z = f (i+j) := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range' hj,Nat.one_mul]
  rfl
theorem low_length : (lows h p l c).length=lengthAt l - 7:=by
 rw [lows,List.length_map,List.length_range']
theorem low_row {j : Nat} (hj : j < lengthAt l - 7) :
    ((row h p l c).chains.getD j default)=rowsAt h l (lowStep p l) (init p l c) j:=by
  rw [row_eq]
  have small : j < (lows h p l c).length:=by rw [low_length]; exact hj
  change (lows h p l c ++ highs h p l c).getD j default=_
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left small,← List.getD_eq_getElem?_getD,
    lows,range_entry _ _ _ _ hj,Nat.zero_add]
theorem mid_length : (mids h p l c).length=midCount l:=by
 rw [mids,List.length_map,List.length_range']
theorem high_row {j : Nat} (hj : j < midCount l) :
    ((row h p l c).chains.getD (lengthAt l - 7 + j) default) =
    rowsAt h l (highStep p l ((lows h p l c).map History.finish)) (init p l c) (lengthAt l - 7 + j):=by
  rw [row_eq]
  have big : (lows h p l c).length ≤ lengthAt l - 7 + j:=by rw [low_length]; omega
  have sm : j < (mids h p l c).length:=by rw [mid_length]; exact hj
  change (lows h p l c ++ highs h p l c).getD (lengthAt l-7+j) default=_
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right big,low_length,
      Nat.add_sub_cancel_left,highs,List.getElem?_append_left sm,← List.getD_eq_getElem?_getD]
  exact range_entry _ _ _ _ hj _
theorem end_row {j : Nat} (hj : j < endCount l) :
    ((row h p l c).chains.getD (lengthAt l - 7 + midCount l + j) default) =
    rowsAt h l (lastStep p l ((lows h p l c).map History.finish)
       ((mids h p l c).map History.finish)) (init p l c) (lengthAt l - 7 + midCount l + j):=by
  rw [row_eq]
  have big : (lows h p l c).length ≤ lengthAt l - 7 + (midCount l + j):=by rw [low_length]; omega
  have ge : (mids h p l c).length ≤ midCount l + j:=by rw [mid_length]; omega
  change (lows h p l c ++ highs h p l c).getD (lengthAt l-7+midCount l+j) default=_
  rw [List.getD_eq_getElem?_getD,Nat.add_assoc (lengthAt l - 7) (midCount l) j,
      List.getElem?_append_right big,low_length,Nat.add_sub_cancel_left,
      highs,List.getElem?_append_right ge,mid_length,Nat.add_sub_cancel_left,
      ← Nat.add_assoc (lengthAt l - 7) (midCount l) j,
      ← List.getD_eq_getElem?_getD]
  exact range_entry _ _ _ _ hj _
def records (ds : List Nat) : Prop :=
 ∀ j < lengthAt l,Fts.chainAt v (base l + j) =
  opened ((row h p l c).chains.getD j default) (alphabet l - 1) (ds.getD j 0)
theorem issued_records (r : Nat) (packed : ∀ j < lengthAt l,
  Fts.chainAt v (base l+j)=(wotsChains l r (row h p l c)).getD j 0) :
  records h p l c v (unrank l r):=by
 intro j hj
 rw [packed j hj,wotsChains,List.getD_eq_getElem?_getD,List.getElem?_map,
  List.getElem?_range hj]
 rfl
theorem points_small (r j : Nat) (hj : j < lengthAt l) :
   ((wotsChains l r (row h p l c)).getD j 0).toNat < 152*2^121:=by
 simp only [wotsChains,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,
   Option.map_some,Option.getD_some]
 by_cases small : j < lengthAt l - 7
 · rw [← List.getD_eq_getElem?_getD,low_row h p l c small]
   exact opened_small (low_same h p l j) _ _ _ _ (head_small ..)
 let a:=lengthAt l - 7
 have high : j-a < 7:=by unfold a; omega
 by_cases mid : j-a < midCount l
 · have e:=high_row h p l c mid
   have add : lengthAt l - 7 + (j-a)=j:=by unfold a; omega
   rw [add] at e
   rw [← List.getD_eq_getElem?_getD,e]
   exact opened_small (high_same h p l _ j) _ _ _ _ (head_small ..)
 · have hj' : j-(a+midCount l) < endCount l:=by unfold endCount; omega
   have e:=end_row h p l c hj'
   have add : lengthAt l - 7 + midCount l + (j-(a+midCount l))=j:=by unfold a at *; omega
   rw [add] at e
   rw [← List.getD_eq_getElem?_getD,e]
   exact opened_small (last_same h p l _ _ j) _ _ _ _ (head_small ..)
end A156.Frozen.HT
end
section
namespace A156.Port
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace A156.Frozen
inductive Request where
 | keygen (sk : Secret)
 | sign (sk : Secret) (m : Message)
 | verify (m : Message) (pk : Key) (sig : Signature)
def Output : Request→ Type
 | .keygen _=>Key
 | .sign _ _=>Signature
 | .verify _ _ _=>Unit
def verdict : Bool→ Option Unit
 | true=>some ()
 | false=>none
def reference : (r : Request)→ Job (Option (Output r))
 | .keygen sk=>link (generate sk) fun pk => .done (some pk)
 | .sign sk m=>signFull Wire.pack sk m
 | .verify m pk sig=>link (verify verifier pk m sig) fun ok => .done (verdict ok)
attribute [local irreducible] generate verify signFull verifier
theorem gen_run (h : World) (sk : Secret) :
  play h (reference (.keygen sk)) =
  ((play h (generate sk)).1,some (play h (generate sk)).2):=by
 simp only [reference,play_link,play,List.append_nil]
 rfl
theorem sign_run (h : World) (sk : Secret) (m : Message) :
  play h (reference (.sign sk m))=play h (signFull Wire.pack sk m):=rfl
theorem verify_run (h : World) (pk : Key) (m : Message) (sig : Signature) :
  play h (reference (.verify m pk sig)) =
  ((play h (verify verifier pk m sig)).1,verdict (play h (verify verifier pk m sig)).2):=by
 simp only [reference,play_link,play,List.append_nil]
 rfl
theorem verdict_iff (b : Bool) : verdict b=some () ↔ b=true:=by
 cases b <;> simp [verdict]
theorem verify_ceiling (h : World) (pk : Key) (m : Message) (sig : Signature) :
  let log:=(play h (reference (.verify m pk sig))).1
  log.length ≤ 2251∧blocks log ≤ 2252:=by
 rw [verify_run]
 exact verify_cost h pk m sig
theorem verify_exact (h : World) (pk : Key) (m : Message) (sig : Signature)
  (ok : (play h (reference (.verify m pk sig))).2=some ()) :
  let log:=(play h (reference (.verify m pk sig))).1
  log.length=2251∧blocks log=2252:=by
 rw [verify_run] at ok ⊢
 exact accepted_cost h pk m sig ((verdict_iff _).mp ok)
end A156.Port
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
open A156.Codec (CodecValue)
variable (h : World) (p : Position) (l : Layer) (c : Nat) (v : CodecValue)
theorem suffix_values (mk : Nat→ Nat→ Node→ Query)
  (step : Steps) (init : Nat→ Node) (co : ∀ i,Correspond h (step i) (mk i))
  (ds : List Nat) (j : Nat) (bound : ∀ d ∈ ds,d < alphabet l)
  (openings : ∀ k < ds.length,Fts.chainAt v (base l + (j+k)) =
   opened (rowsAt h l step init (j+k)) (alphabet l-1) (ds.getD k 0)) :
  (play h (suffixes v l mk ds j)).2 =
   ((List.range' j ds.length).map (rowsAt h l step init)).map History.finish := by
 induction ds generalizing j with
 | nil=>rfl
 | cons d ds ih =>
  have head:=openings 0 (by simp)
  rw [Nat.add_zero,List.getD_cons_zero] at head
  have cap:=bound d List.mem_cons_self
  have done:=replay_cut (co j) (alphabet l-1) d (by omega) (init j)
  have tail : ∀ k < ds.length,Fts.chainAt v (base l + (j+1+k)) =
    opened (rowsAt h l step init (j+1+k)) (alphabet l-1) (ds.getD k 0):=by
   intro k hk
   have e:=openings (k+1) (by simp [hk])
   rw [List.getD_cons_succ,show j+(k+1)=j+1+k by omega] at e
   exact e
  rw [suffixes,link_result,link_result,done_result,head]
  rw [ih (j+1) (fun t ht=>bound t (List.mem_cons_of_mem _ ht)) tail]
  rw [List.length_cons,List.range'_succ,List.map_cons,List.map_cons]
  exact congrArg (fun z=>z::_) (congrArg Prod.snd done)
theorem low_values (ds : List Nat) (ok : Poly.OK (alphabet l) (lengthAt l) (sumAt l) ds)
  (inps : records h p l c v ds) :
  (play h (suffixes v l (basic p l) (ds.take (lengthAt l-7)) 0)).2 =
   (lows h p l c).map History.finish:=by
 let a:=lengthAt l - 7
 have take : (ds.take a).length=a:=by
  rw [List.length_take,ok.length,Nat.min_eq_left (Nat.sub_le _ _)]
 have ins : ∀ k < (ds.take a).length,Fts.chainAt v (base l + (0+k)) =
   opened (rowsAt h l (lowStep p l) (init p l c) (0+k))
    (alphabet l-1) ((ds.take a).getD k 0):=by
  intro k hk
  rw [take] at hk
  have e:=inps k (by unfold a at hk; omega)
  rw [low_row h p l c hk] at e
  rw [Nat.zero_add,List.getD_eq_getElem?_getD,List.getElem?_take,if_pos hk]
  exact e
 have eq:=suffix_values h l v _ _ _ (low_same h p l) (ds.take a) 0
  (fun d hd=>ok.bound d (List.mem_of_mem_take hd)) ins
 rw [take] at eq
 exact eq
theorem mid_values (ds : List Nat) (ok : Poly.OK (alphabet l) (lengthAt l) (sumAt l) ds)
   (inps : records h p l c v ds) :
   (play h (suffixes v l (folded p l ((lows h p l c).map History.finish))
      ((ds.drop (lengthAt l-7)).take (midCount l)) (lengthAt l-7))).2 =
     (mids h p l c).map History.finish:=by
 let a:=lengthAt l - 7
 have enough:=(chain_layout.2.2.2.2.2 l).1
 let es:=(lows h p l c).map History.finish
 have m : midCount l ≤ 7:=by unfold midCount; split <;> decide
 have take : ((ds.drop a).take (midCount l)).length=midCount l:=by
   rw [List.length_take,List.length_drop,ok.length,Nat.min_eq_left]; unfold a; omega
 have ins : ∀ k < ((ds.drop a).take (midCount l)).length,Fts.chainAt v (base l + (a+k)) =
     opened (rowsAt h l (highStep p l es) (init p l c) (a+k))
       (alphabet l-1) (((ds.drop a).take (midCount l)).getD k 0):=by
   intro k hk
   rw [take] at hk
   have e:=inps (lengthAt l - 7 + k) (by omega)
   rw [high_row h p l c hk] at e
   rw [List.getD_eq_getElem?_getD,List.getElem?_take,if_pos hk,List.getElem?_drop]
   exact e
 have eq:=suffix_values h l v _ _ _ (high_same h p l es) ((ds.drop a).take (midCount l)) a
   (fun d hd=>ok.bound d (List.mem_of_mem_drop (List.mem_of_mem_take hd))) ins
 rw [take] at eq
 exact eq
theorem last_values (ds : List Nat) (ok : Poly.OK (alphabet l) (lengthAt l) (sumAt l) ds)
   (inps : records h p l c v ds) :
   (play h (suffixes v l (phased p l ((lows h p l c).map History.finish)
       ((mids h p l c).map History.finish))
      ((ds.drop (lengthAt l-7)).drop (midCount l)) (lengthAt l-7+midCount l))).2 =
     (ends h p l c).map History.finish:=by
 let a:=lengthAt l - 7
 have enough:=(chain_layout.2.2.2.2.2 l).1
 let es:=(lows h p l c).map History.finish
 let ms:=(mids h p l c).map History.finish
 have drop : ((ds.drop a).drop (midCount l)).length=endCount l:=by
   rw [List.length_drop,List.length_drop,ok.length]; unfold a endCount; omega
 have ins : ∀ k < ((ds.drop a).drop (midCount l)).length,
     Fts.chainAt v (base l + (a + midCount l + k)) =
     opened (rowsAt h l (lastStep p l es ms) (init p l c) (a + midCount l + k))
       (alphabet l-1) (((ds.drop a).drop (midCount l)).getD k 0):=by
   intro k hk
   rw [drop] at hk
   have e:=inps (lengthAt l - 7 + midCount l + k) (by unfold endCount at hk; omega)
   rw [end_row h p l c hk] at e
   rw [List.getD_eq_getElem?_getD,List.drop_drop,List.getElem?_drop]
   exact e
 have eq:=suffix_values h l v _ _ _ (last_same h p l es ms) ((ds.drop a).drop (midCount l))
   (a+midCount l) (fun d hd=>ok.bound d (List.mem_of_mem_drop (List.mem_of_mem_drop hd))) ins
 rw [drop] at eq
 exact eq
theorem honest_leaf (ds : List Nat) (ok : Poly.OK (alphabet l) (lengthAt l) (sumAt l) ds)
  (inps : records h p l c v ds) :
  (play h (leaf p v l ds)).2=(row h p l c).node:=by
 rw [leaf,link_result,low_values h p l c v ds ok inps,link_result,
  mid_values h p l c v ds ok inps,link_result,last_values h p l c v ds ok inps,
  Fts.play_step120,row_eq]
theorem issued_leaf (r : Nat) (hr : r < nRanks l)
  (packed : ∀ j < lengthAt l,Fts.chainAt v (base l+j) =
   (wotsChains l r (row h p l c)).getD j 0) :
  (play h (leaf p v l (unrank l r))).2=(row h p l c).node :=
 honest_leaf h p l c v _ (Poly.unrank_ok l r hr) (issued_records h p l c v r packed)
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
open A156.Codec (CodecValue)
theorem route_head (q n : Nat) : route (n+1) q=q.testBit n :: route n q:=by
 unfold route
 rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
  List.map_cons]
def focus (q j : Nat) (a : Pick) : VT:=if q.testBit j then a.2 else a.1
def other (q j : Nat) (a : Pick) : VT:=if q.testBit j then a.1 else a.2
theorem orient_pick (q j : Nat) (a : Pick) :
   Fts.orient (q / 2^j) (focus q j a).val (other q j a).val=nodes a:=by
 unfold Fts.orient focus other
 rw [Nat.testBit_eq_decide_div_mod_eq]
 by_cases e : q/2^j%2=0
 · simp [e,nodes]
 · have b : q/2^j%2=1 := by omega
   simp [b,nodes]
theorem side_agree {a : Pick} {b : Nat} (q j : Nat)
    (ok : agree b a.1.val a.2.val=true) :
    agree b (focus q j a).val (other q j a).val=true:=by
  unfold focus other
  split
  · exact beq_iff_eq.mpr (beq_iff_eq.mp ok).symm
  exact ok
def depth (p : Position) (l : Layer):=pathLen p l - 2
def bits (p : Position) (l : Layer) (j : Nat) :=
 if j=0 then 0 else mBit l.val (pathLen p l - (j+1))
def initial (p : Position) (l : Layer):=index p l / 2
def level (p : Position) (l : Layer) (j : Nat):=startHeight p l + 1 + j
def loc (p : Position) (l : Layer) (j : Nat):=initial p l / 2^j
def bottom (h : World) (p : Position) (l : Layer) (x first : Node) (n : Nat) :=
 project 120 (h (branch p l (initial p l) (startHeight p l) n (Fts.orient (index p l) x first)))
def combine (h : World) (p : Position) (l : Layer) (j : Nat) (a : Pick) :=
 project 120 (h (branch p l (loc p l j/2) (level p l j) 0 (nodes a)))
inductive Line (h : World) (p : Position) (l : Layer) (x first : Node) : Nat→ VT→ Prop
 | low (n : Nat) (hn : n < R l.val) : Line h p l x first 0 (.low (bottom h p l x first n) n)
 | up {j : Nat} (a : Pick)
     (live : Line h p l x first j (focus (initial p l) j a))
     (small : (other (initial p l) j a).val.toNat < 152 * 2^120)
     (yes : agree (bits p l j) a.1.val a.2.val=true) :
     Line h p l x first (j+1) (.up (combine h p l j a) a.1 a.2)
structure RightPick (h : World) (p : Position) (l : Layer) (x first : Node) (a : Pick) : Prop where
 live : Line h p l x first (depth p l) (focus (initial p l) (depth p l) a)
 small : (other (initial p l) (depth p l) a).val.toNat < 152 * 2^120
 yes : agree (bits p l (depth p l)) a.1.val a.2.val=true
def opening (p : Position) (l : Layer) (a : Pick) :=
 openPair a (pathBits l.val (leafAt p l))
theorem opening_eq (p : Position) (l : Layer) (a : Pick) :
  opening p l a =
   let n:=depth p l
   let q:=initial p l
   let v:=(focus q n a).path (route n q)
   (v.1 ++ [(other q n a).val],v.2):=by
 have eq : ht l.val - shorten l.val (leafAt p l) - 1=depth p l + 1:=by
  change pathLen p l - 1=pathLen p l - 2 + 1
  have:=(path_bounds p l).1
  omega
 rw [opening,pathBits,eq,route_head,openPair]
 rfl
theorem loc_next (p : Position) (l : Layer) (j : Nat) :
  loc p l (j+1)=loc p l j / 2:=by
 rw [loc,loc,Nat.div_div_eq_div_mul,Nat.pow_succ]
def fields (p : Position) (l : Layer) (v : CodecValue) (ys : List Node) :=
 ∀ j < ys.length,∀ cur,agree (bits p l j) cur (ys.getD j 0)=true→
  Fts.sibAt p v (laySlot p l+j) cur=ys.getD j 0
def loaded (p : Position) (l : Layer) (v : CodecValue) (a : Pick) (top : Nat) :=
 let op:=opening p l a
 nonce v l=op.2 ∧
 (∀ j < width p l,∀ cur,agree (bits p l j) cur (op.1.getD j 0)=true→
  Fts.sibAt p v (laySlot p l+j) cur=op.1.getD j 0) ∧
 (l=3→ top=(op.1.getLastD 0).toNat / 2^19)
theorem drop_tail {xs : List Node} {n : Nat} (len : xs.length=n) (x : Node)
    {j : Nat} (hj : j < n) : (xs ++ [x]).getD j 0=xs.getD j 0:=by
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega)]
theorem last_tail {xs : List Node} {n : Nat} (len : xs.length=n) (x : Node) :
    (xs ++ [x]).getD n 0=x:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),len,Nat.sub_self]
  rfl
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
open A156.Codec (CodecValue)
theorem climb_add (h : World) (p : Position) (v : CodecValue) (l : Layer)
   (m n j k i : Nat) (x : Node) :
   (play h (climb p v l (m+n) j k i x)).2 =
     (play h (climb p v l n (j+m) (k+m) (i/2^m)
       (play h (climb p v l m j k i x)).2)).2:=by
 induction m generalizing j k i x with
 | zero=>rw [Nat.zero_add,Nat.add_zero,Nat.add_zero,Nat.pow_zero,Nat.div_one]; rfl
 | succ m ih =>
   rw [Nat.succ_add]
   conv=>lhs; arg 1; arg 2; rw [climb]
   rw [ask_result]
   conv=>rhs; arg 1; arg 2; arg 8; arg 1; arg 2; rw [climb]
   rw [ask_result]
   have recStep:=ih (j+1) (k+1) (i/2)
     (project 120 (h (branch p l (i/2) k 0 (Fts.orient i x (Fts.sibAt p v (laySlot p l+j) x)))))
   rw [Nat.div_div_eq_div_mul,← Nat.pow_succ',show k+1+m=k+(m+1) by omega,
     show j+1+m=j+(m+1) by omega] at recStep
   exact recStep
def follow (h : World) (p : Position) (v : CodecValue) (l : Layer)
  (x first : Node) (n j : Nat) :=
 (play h (climb p v l j 0 (startHeight p l+1) (initial p l)
   (bottom h p l x first n))).2
theorem follow_step (h : World) (p : Position) (v : CodecValue) (l : Layer)
  (x first : Node) (n j : Nat) :
  follow h p v l x first n (j+1) =
   let y:=follow h p v l x first n j
   let sibling:=Fts.sibAt p v (laySlot p l+j) y
   project 120 (h (branch p l (loc p l j/2) (level p l j) 0
    (Fts.orient (loc p l j) y sibling))):=by
 unfold follow
 rw [climb_add h p v l j 1,Nat.zero_add,climb,ask_result]
 rfl
def linePath (p : Position) (l : Layer) (j : Nat) (w : VT) :=
 w.path (route j (initial p l))
theorem line_up (p : Position) (l : Layer) (j : Nat) (z : Node) (a : Pick) :
  linePath p l (j+1) (.up z a.1 a.2) =
   let r:=linePath p l j (focus (initial p l) j a)
   (r.1 ++ [(other (initial p l) j a).val],r.2):=by
 rw [linePath,route_head,VT.path]
 rfl
variable {h : World} {p : Position} {l : Layer} {x first : Node}
  {j : Nat} {w : VT} {a : Pick}
theorem extend_bounds {xs : List Node} {j : Nat} (len : xs.length=j)
    (all : ∀ i < j,(xs.getD i 0).toNat < 152*2^120) {y : Node}
    (small : y.toNat < 152*2^120) :
    ∀ i < j+1,((xs ++ [y]).getD i 0).toNat < 152*2^120:=by
  intro i hi
  by_cases e : i < j
  · rw [drop_tail len y e]
    exact all i e
  rw [show i=j by omega,last_tail len y]
  exact small
theorem Line.bounds (valid : Line h p l x first j w) :
   let r:=linePath p l j w
   r.1.length=j∧r.2 < R l.val ∧
     ∀ i < j,(r.1.getD i 0).toNat < 152*2^120:=by
 induction valid with
 | low n hn=>exact ⟨rfl,hn,by intro i hi; omega⟩
 | up a _ small _ ih =>
   dsimp only
   rw [line_up p l _ _ a]
   exact ⟨by simp only [List.length_append,List.length_singleton,ih.1],ih.2.1,
     extend_bounds ih.1 ih.2.2 small⟩
theorem Line.replay (valid : Line h p l x first j w) (v : CodecValue)
  (input : fields p l v (linePath p l j w).1) :
  follow h p v l x first (linePath p l j w).2 j=w.val:=by
 induction valid with
 | low n _=>rfl
 | @up j a live small yes ih =>
  rw [line_up p l j _ a] at input ⊢
  let ys:=(linePath p l j (focus (initial p l) j a)).1
  let sib:=(other (initial p l) j a).val
  have len : ys.length=j:=live.bounds.1
  change fields p l v (ys ++ [sib]) at input
  have fields0 : fields p l v ys:=by
   intro i hi
   have e:=input i (by simp; omega)
   rw [drop_tail len sib (by omega)] at e
   exact e
  have fetch:=input j (by simp [len])
  rw [last_tail len sib] at fetch
  have read:=fetch _ (side_agree (a:=a) (initial p l) j yes)
  dsimp only
  rw [follow_step,ih fields0]
  dsimp only
  rw [read]
  unfold sib
  unfold loc
  rw [orient_pick]
  rfl
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Sampling A156.Trace A156.Paid A156.Window
open A156.Codec (CodecValue)
variable {h : World} {p : Position} {l : Layer} {x first : Node} {a : Pick}
theorem RightPick.bounds (valid : RightPick h p l x first a) :
   let r:=opening p l a
   r.1.length=pathLen p l - 1∧r.2 < R l.val ∧
     ∀ i < pathLen p l - 1,(r.1.getD i 0).toNat < 152 * 2^120:=by
 have eq : pathLen p l - 1=depth p l + 1:=by
   have:=(path_bounds p l).1
   unfold depth
   omega
 rw [eq,opening_eq]
 have b:=valid.live.bounds
 unfold linePath at b
 exact ⟨by simp only [List.length_append,List.length_singleton,b.1],b.2.1,
   extend_bounds b.1 b.2.2 valid.small⟩
theorem depth_bits (p : Position) (l : Layer) : bits p l (depth p l)=mBit l.val 1:=by
 have len:=(path_bounds p l).1
 rw [bits,depth,if_neg (by omega),show pathLen p l - (pathLen p l - 2 + 1)=1 by omega]
theorem on_right (p : Position) (l : Layer) :
   let n:=depth p l
   n ≤ width p l∧(l ≠ 3→ n < width p l):=by
 have:=(path_bounds p l).1
 simp only [depth,width]
 by_cases three : l=3
 · rw [if_pos three]; exact ⟨by omega,fun ne=>False.elim (ne three)⟩
 rw [if_neg three]; exact ⟨by omega,fun _=>by omega⟩
theorem last_orient (p : Position) (l : Layer) (v : CodecValue)
   (a : Pick) (top : Nat)
   (valid : RightPick h p l x first a) (data : loaded p l v a top) :
   lastPair p v l top (focus (initial p l) (depth p l) a).val=nodes a:=by
 let n:=depth p l
 let q:=initial p l
 let y:=(focus q n a).val
 let sib:=(other q n a).val
 have form : index p l / 2^(n+1)=q / 2^n:=by rw [Nat.pow_succ',← Nat.div_div_eq_div_mul]; rfl
 change Fts.orient (index p l / 2^(n+1)) y
   (if l=3 then topJoin top y else Fts.sibAt p v (laySlot p l+n) y)=nodes a
 have yes : agree (bits p l n) y sib=true:=side_agree (a:=a) q n valid.yes
 have eq : (if l=3 then topJoin top y else Fts.sibAt p v (laySlot p l+n) y)=sib:=by
   split
   · rename_i hi
     have above : top=sib.toNat / 2^19:=by
       have b:=data.2.2 hi
       rw [opening_eq] at b
       simpa [List.getLast?_append,sib,q,n] using b
     have bits19 : bits p l n=19:=by
       unfold n
       rw [depth_bits,hi]
       exact key_bits
     rw [bits19] at yes
     rw [above]
     exact pair_splice _ _ valid.small (beq_iff_eq.mp yes).symm
   · rename_i lo
     have fetch:=data.2.1 n ((on_right p l).2 lo)
     rw [opening_eq] at fetch
     dsimp only at fetch
     change ∀ cur,agree (bits p l n) cur
         (((linePath p l n (focus q n a)).1 ++ [sib]).getD n 0)=true→
       Fts.sibAt p v (laySlot p l+n) cur =
         ((linePath p l n (focus q n a)).1 ++ [sib]).getD n 0 at fetch
     rw [last_tail valid.live.bounds.1 sib] at fetch
     exact fetch y yes
 rw [eq,form]
 exact orient_pick q n a
theorem RightPick.replay (valid : RightPick h p l x first a) (v : CodecValue) (top : Nat)
   (data : loaded p l v a top) :
   (play h (path p v l first top x)).2=nodes a:=by
 have len:=valid.live.bounds.1
 have data' := data
 unfold loaded at data'
 rw [opening_eq] at data'
 let n:=depth p l
 let q:=initial p l
 let s:=(other q n a).val
 let ys:=(linePath p l n (focus q n a)).1
 have input : fields p l v ys:=by
   intro j hj
   have small : j < n:=by unfold n; rw [←len]; exact hj
   have read:=data'.2.1 j (Nat.lt_of_lt_of_le small (on_right p l).1)
   dsimp only at read
   change ∀ cur,agree (bits p l j) cur ((ys ++ [s]).getD j 0)=true→
      Fts.sibAt p v (laySlot p l+j) cur=(ys ++ [s]).getD j 0 at read
   rw [drop_tail len s small] at read
   exact read
 rw [path,ask_result,link_result,done_result]
 change lastPair p v l top (follow h p v l x first (nonce v l) n)=_
 have same : nonce v l=(linePath p l n (focus q n a)).2:=data'.1
 rw [same,valid.live.replay v input]
 exact last_orient p l v a top valid data
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling
theorem even_depth : ∀ l : Layer,deep l.val / 8 * 8=deep l.val:=by decide +kernel
theorem actual (p : Position) (l : Layer) :
  atLeaf l.val (startHeight p l) (index p l)=leafAt p l:=by
 unfold atLeaf startHeight index shorten leafIndex
 split <;> simp <;> omega
theorem row_pair (p : Position) (l : Layer) (xs : Nodes) :
   (treeCtx l.val (treeAt p l) xs).lv (startHeight p l + 1) (initial p l) =
     Fts.orient (index p l) (xs.getD (leafAt p l) 0) (neighbor l.val (leafAt p l) xs):=by
 let i:=index p l
 have next : (i^^^1)/2=i/2:=by rw [Nat.xor_div_two]; simp
 have parity : (i^^^1)%2=1 ↔ ¬ (i%2=1):=by simp
 let f:=fun j=>xs.getD (atLeaf l.val (startHeight p l) j) 0
 have e : f i=xs.getD (leafAt p l) 0:=by unfold f i; rw [actual]
 rw [← e]
 change (f (2*(i/2)),f (2*(i/2)+1))=Fts.orient i (f i) (f (i^^^1))
 unfold Fts.orient
 split
 · rw [show 2*(i/2)+1=(i^^^1) by omega,show 2*(i/2)=i by omega]
 · rw [show 2*(i/2)+1=i by omega,show 2*(i/2)=(i^^^1) by omega]
theorem split_geometry (p : Position) (l : Layer) :
  let u:=initial p l
  let nd:=deep l.val/2
  (startHeight p l=0∧u < nd) ∨
  (startHeight p l=1∧nd ≤ 2*u∧nd ≤ 4*(u/2)):=by
 have even:=even_depth l
 simp only [initial,index,leafIndex,startHeight,shorten]
 split <;> omega
theorem index_bound (p : Position) (l : Layer) :
   initial p l < 2^(pathLen p l-1):=by
 change leafIndex l.val (leafAt p l) / 2 < 2 ^ (ht l.val-shorten l.val (leafAt p l)-1)
 rcases four_layers l with rfl | rfl | rfl | rfl
 · change (if 512 ≤ p.f0.val then 512/2+(p.f0.val-512) else p.f0.val)/2 <
     2^(9-(if 512 ≤ p.f0.val then 1 else 0)-1)
   split <;> omega
 · change (if 960 ≤ p.f1.val then 960/2+(p.f1.val-960) else p.f1.val)/2 <
     2^(10-(if 960 ≤ p.f1.val then 1 else 0)-1)
   split <;> omega
 · change (if 512 ≤ p.f2.val then 512/2+(p.f2.val-512) else p.f2.val)/2 <
     2^(9-(if 512 ≤ p.f2.val then 1 else 0)-1)
   split <;> omega
 · change (if 312 ≤ p.f3.val then 312/2+(p.f3.val-312) else p.f3.val)/2 <
     2^(9-(if 312 ≤ p.f3.val then 1 else 0)-1)
   split <;> omega
theorem root_index (p : Position) (l : Layer) :
  loc p l (depth p l + 1)=0:=by
 rw [loc,depth,show pathLen p l-2+1=pathLen p l-1 by have:=(path_bounds p l).1; omega]
 exact Nat.div_eq_of_lt (index_bound p l)
theorem branch_index (p : Position) (l : Layer) (j : Nat) :
  loc p l j=if (initial p l).testBit j then 2 * loc p l (j+1)+1 else 2*loc p l (j+1):=by
 rw [Nat.testBit_eq_decide_div_mod_eq,loc_next]
 simp only [loc,decide_eq_true_eq]
 split <;> omega
end A156.Frozen.HT
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling
def sub (p : Position) (l : Layer) (j i : Nat) :=
 shape l.val (deep l.val/2) (startHeight p l+j) (pathLen p l-(j+1)) i
theorem bottom_tip (p : Position) (l : Layer) :
   sub p l 0 (loc p l 0) = .tip (R l.val):=by
 simp only [sub,loc,Nat.pow_zero,Nat.div_one,Nat.add_zero]
 rcases split_geometry p l with ⟨e,_⟩ | ⟨e,small,_⟩
 · rw [e,shape]; rfl
 rw [e,shape,if_pos ⟨rfl,small⟩]; rfl
theorem at_bottom (p : Position) (l : Layer) (j : Nat) :
   let s:=startHeight p l + j
   let nd:=deep l.val/2
   let q:=loc p l (j+1)
   ¬(s=0∧nd ≤ 2*q) ∧
     ((s=0∨(s=1∧nd ≤ 4*q)) ↔ j=0):=by
 rcases j with _ | _ | j
 · rw [loc_next]
   simp only [loc,Nat.pow_zero,Nat.div_one]
   rcases split_geometry p l with ⟨a,b⟩ | ⟨a,b,f⟩
   · simp [a]; omega
   · simp [a]; omega
 · rw [loc_next,loc_next]
   simp only [loc,Nat.pow_zero,Nat.div_one]
   rcases split_geometry p l with ⟨a,b⟩ | ⟨a,b,f⟩ <;> omega
 dsimp only
 omega
theorem sub_join (p : Position) (l : Layer) (j : Nat) (hj : j ≤ depth p l) :
  let i:=loc p l (j+1)
  ∃ n,sub p l (j+1) i =
   .join (bits p l j) n (sub p l j (2*i)) (sub p l j (2*i+1)):=by
 have enough:=(path_bounds p l).1
 have lev : pathLen p l - (j+1+1) + 1=pathLen p l - (j+1):=by unfold depth at hj; omega
 obtain ⟨no,yes⟩:=at_bottom p l j
 dsimp only at no yes ⊢
 unfold sub
 rw [← Nat.add_assoc,shape,if_neg no,lev]
 simp only [yes]
 exact ⟨_,rfl⟩
theorem top_base (p : Position) (l : Layer) :
   sub p l (depth p l+1) (loc p l (depth p l+1))=htShape l.val ∧
   level p l (depth p l+1)=ht l.val:=by
 have e : 8 ≤ ht l.val - startHeight p l:=(path_bounds p l).1
 rw [sub,root_index,level,htShape]
 simp only [depth,pathLen]
 rw [show startHeight p l + (ht l.val-startHeight p l-2+1) = ht l.val-1 by omega,
     show ht l.val-startHeight p l-(ht l.val-startHeight p l-2+1+1)=0 by omega]
 exact ⟨rfl,by omega⟩
theorem ht_small {h : World} {p : Position} {l : Layer} {rs : Nodes}
    {t : Tr} {k i : Nat} {w : VT}
    (good : ValidVT h (treeCtx l.val (treeAt p l) rs) t k i w) :
    w.val.toNat < 152*2^120:=by
  cases good with
  | low _ e=>rw [VT.val,e]; exact Fts.project_lt 120 (by decide) _
  | up _ _ _ e=>rw [VT.val,e]; exact Fts.project_lt 120 (by decide) _
end A156.Frozen.HT
end
section
namespace A156.Port
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace A156.Frozen
structure Result (A : Type) where
 output : Option A
 cycles : Nat
 compressions : Nat
abbrev Execution:=(r : Request)→ Job (Result (Output r))
def reads (M : Execution) (h : World) (r : Request):=(play h (M r)).1
def outcome (M : Execution) (h : World) (r : Request):=(play h (M r)).2
structure Refines (M : Execution) : Prop where
 agrees : ∀ h r,(reads M h r,(outcome M h r).output)=play h (reference r)
 charged : ∀ h r,(outcome M h r).compressions=blocks (reads M h r)
 hash_cycles : ∀ h r,130 * (outcome M h r).compressions ≤ (outcome M h r).cycles
variable {M : Execution}
theorem log_eq (ok : Refines M) (h : World) (r : Request) :
  reads M h r=(play h (reference r)).1:=congrArg Prod.fst (ok.agrees h r)
theorem output_eq (ok : Refines M) (h : World) (r : Request) :
  (outcome M h r).output=(play h (reference r)).2:=congrArg Prod.snd (ok.agrees h r)
theorem compressed (ok : Refines M) (h : World) (r : Request) :
  (outcome M h r).compressions=blocks (play h (reference r)).1:=by
 rw [ok.charged,log_eq ok]
theorem stable (ok : Refines M) (h g : World) (r : Request) :
  play g (M r)=play h (M r) ↔ play g (reference r)=play h (reference r):=by
 rw [play_eq_iff,play_eq_iff,← log_eq ok]
 rfl
theorem order (ok : Refines M) (h : World) (r : Request) (i : Nat) :
  (reads M h r)[i]? = (play h (reference r)).1[i]? := by rw [log_eq ok]
theorem calls (ok : Refines M) (h : World) (r : Request) :
  (reads M h r).length=(play h (reference r)).1.length:=by rw [log_eq ok]
theorem visits (ok : Refines M) (h : World) (r : Request) (q : Query) :
  ((reads M h r).map Prod.fst).countP (fun x=>decide (x=q)) =
  ((play h (reference r)).1.map Prod.fst).countP (fun x=>decide (x=q)):=by
 rw [log_eq ok]
end A156.Port
end
section
namespace A156.Port
open A156.Flow A156.Sampling A156.Window A156.Paid A156.Trace A156.Frozen
def countFrom {A : Type} (n : Nat) : Job (Option A)→ Job (Result A)
  | .done y => .done ⟨y,130 * n,n⟩
  | .ask q k => .ask q (fun a=>countFrom (n + (q.1+1)) (k a))
def meter : Execution:=fun r=>countFrom 0 (reference r)
abbrev Visible (r : Request):=Option (Output r) × Nat
def observe (M : Execution) (r : Request) : Job (Visible r) :=
 link (M r) (fun v => .done (v.output,v.compressions))
theorem observed_run {M : Execution} (ok : Refines M) (h : World) (r : Request) :
    play h (observe M r) =
      let u:=play h (reference r)
      (u.1,u.2,blocks u.1):=by
  simp only [observe,play_link,play,List.append_nil]
  change (reads M h r,(outcome M h r).output,(outcome M h r).compressions)=_
  rw [log_eq ok,output_eq ok,compressed ok]
inductive Session (A : Type) where
 | finish (val : A)
 | query (q : Query) (next : Answer→ Session A)
 | invoke (r : Request) (next : Visible r→ Session A)
def simulate {A : Type} (M : Execution) : Session A→ Job A
  | .finish a => .done a
  | .query q k => .ask q fun v=>simulate M (k v)
  | .invoke r k=>link (observe M r) fun v=>simulate M (k v)
end A156.Port
end
section
namespace A156.Frozen.HT
open A156.Flow A156.Window A156.Sampling
variable {h : World} {p : Position} {l : Layer} {rs : Nodes}
def emits (h : World) (p : Position) (l : Layer) (rs : Nodes) (j : Nat) (a : Pick) :=
 ValidPick h (treeCtx l.val (treeAt p l) rs) (sub p l (j+1) (loc p l (j+1)))
  (level p l (j+1)) (loc p l (j+1)) a
def found (h : World) (p : Position) (l : Layer) (rs : Nodes) (j : Nat) (w : VT) :=
 ValidVT h (treeCtx l.val (treeAt p l) rs) (sub p l j (loc p l j))
  (level p l j) (loc p l j) w
theorem emits.children {j : Nat} {a : Pick} (ok : emits h p l rs j a)
    (hj : j ≤ depth p l) :
    found h p l rs j (focus (initial p l) j a) ∧
    (other (initial p l) j a).val.toNat < 152*2^120 ∧
      agree (bits p l j) a.1.val a.2.val=true:=by
  obtain ⟨cap,shape⟩:=sub_join p l j hj
  unfold emits at ok
  rw [shape,ValidPick,show level p l (j+1)-1=level p l j by unfold level; omega] at ok
  refine ⟨?_,?_,ok.2.2⟩
  · unfold found focus
    rw [branch_index p l j]
    split
    · exact ok.2.1
    exact ok.1
  · unfold other
    split
    · exact ht_small ok.1
    exact ht_small ok.2.1
theorem found.join {j : Nat} {w : VT} (ok : found h p l rs (j+1) w)
    (hj : j ≤ depth p l) :
    ∃ a,emits h p l rs j a∧w = .up (combine h p l j a) a.1 a.2:=by
  obtain ⟨cap,shape⟩:=sub_join p l j hj
  unfold found at ok
  rw [shape] at ok
  cases ok with
  | @up _ _ _ _ _ _ x a d left right same value =>
    refine ⟨(a,d),?_,?_⟩
    · unfold emits
      rw [shape,ValidPick]
      exact ⟨left,right,same⟩
    · rw [value]
      unfold combine
      rw [←loc_next]
      change VT.up (project 120 (h (branch p l (loc p l (j+1)) (level p l (j+1)-1) 0 (a.val,d.val)))) a d=_
      rw [show level p l (j+1)-1=level p l j by unfold level; omega]
      rfl
theorem found.live {j : Nat} {w : VT} (ok : found h p l rs j w)
    (hj : j ≤ depth p l) :
    Line h p l (rs.getD (leafAt p l) 0) (neighbor l.val (leafAt p l) rs) j w:=by
  induction j generalizing w with
  | zero =>
    unfold found at ok
    rw [bottom_tip,level,Nat.add_zero,loc,Nat.pow_zero,Nat.div_one] at ok
    cases ok with
    | low nonce value =>
      rw [row_pair] at value
      rw [value]
      exact .low _ nonce
  | succ j ih =>
    obtain ⟨a,children,rfl⟩:=ok.join (by omega)
    obtain ⟨live,small,yes⟩:=children.children (by omega)
    exact .up a (ih live (by omega)) small yes
theorem valid_path {a : Pick}
    (ok : ValidPick h (treeCtx l.val (treeAt p l) rs) (htShape l.val) (ht l.val) 0 a) :
    RightPick h p l (rs.getD (leafAt p l) 0) (neighbor l.val (leafAt p l) rs) a:=by
  have good : emits h p l rs (depth p l) a:=by
    rw [emits,(top_base p l).1,(top_base p l).2,root_index]
    exact ok
  obtain ⟨live,small,yes⟩:=good.children (Nat.le_refl _)
  exact ⟨live.live (Nat.le_refl _),small,yes⟩
end A156.Frozen.HT
end

