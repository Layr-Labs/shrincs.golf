-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
section
namespace A156.Poly
open A156.Flow A156.Sampling
def span (sz : Nat→ Nat) (d n : Nat):=sigma n (fun i=>sz (d+i))
theorem next_span (sz : Nat→ Nat) (d n : Nat) :
   span sz d (n+1)=sz d + span sz (d+1) n:=by
 unfold span
 rw [shift_sum,Nat.add_zero]
 apply congrArg (sz d + ·)
 apply sigma_eq
 intro i _
 rw [shift]
 exact congrArg sz (by omega)
theorem selected (sz : Nat→ Nat) (d n fuel r : Nat)
   (enough : n ≤ fuel+1) (good : r < span sz d n) :
   let q:=select sz fuel d r
   d ≤ q.1∧q.1 < d+n∧q.2 < sz q.1:=by
 induction n generalizing d fuel r with
 | zero =>
   simp [span,sigma] at good
 | succ n ih =>
   rw [next_span] at good
   cases fuel with
   | zero =>
     have h : n=0:=by omega
     subst n
     simp [span,sigma] at good
     simp only [select]
     omega
   | succ f =>
     rw [select]
     split
     · dsimp only; omega
     · have k := ih (d+1) f (r-sz d) (by omega) (by omega)
       exact ⟨Nat.le_trans (Nat.le_succ _) k.1,
              Nat.lt_of_lt_of_eq k.2.1 (by omega),k.2.2⟩
structure OK (w n u : Nat) (xs : List Nat) : Prop where
 length : xs.length=n
 bound : ∀ x ∈ xs,x < w
 sum : xs.sum=u
theorem half_ok (w u a n j r : Nat) (hn : n ≤ a) (hj : j ≤ u)
   (hr : r < count (tables w u a) n j) :
   OK w n j (half (tables w u a) w n j r):=by
 induction n generalizing j r with
 | zero =>
   rw [stable _ _ _ _ _ hn,start_count] at hr
   have e : j=0:=by split at hr <;> omega
   subst j
   exact ⟨rfl,by simp [half],rfl⟩
 | succ n ih =>
   let sz:=fun d=>if d ≤ j then count (tables w u a) n (j-d) else 0
   have hc : count (tables w u a) (n+1) j=span sz 0 (min (j+1) w):=by
     rw [stable _ _ _ _ _ hn,recurrence _ _ _ _ hj,span]
     apply sigma_eq
     intro i hi
     rw [Nat.zero_add]
     dsimp only [sz]
     rw [if_pos (by omega),stable _ _ a n _ (by omega)]
   rw [hc] at hr
   let q:=select sz w 0 r
   have hq : q.1 < min (j+1) w∧q.2 < sz q.1 :=
     by simpa only [Nat.zero_add] using (selected sz 0 (min (j+1) w) w r (by omega) hr).2
   have le : q.1 ≤ j:=by omega
   have lt : q.1 < w:=by omega
   have sub : q.2 < count (tables w u a) n (j-q.1):=by
     simpa only [sz,if_pos le] using hq.2
   have next:=ih (j-q.1) q.2 (by omega) (by omega) sub
   let tail:=half (tables w u a) w n (j-q.1) q.2
   change OK w (n+1) j (q.1 :: tail)
   refine ⟨congrArg Nat.succ next.length,?_,?_⟩
   · intro x hx
     rcases List.mem_cons.mp hx with e|e
     · exact e.symm ▸ lt
     · exact next.bound _ e
   · rw [List.sum_cons]
     exact (congrArg (q.1 + ·) next.sum).trans (Nat.add_sub_of_le le)
theorem unrank_ok (l : Layer) (r : Nat) (hr : r < nRanks l) :
   OK (alphabet l) (lengthAt l) (sumAt l) (unrank l r):=by
 let q:=select (bin l) (sumAt l) 0 r
 have h : r < span (bin l) 0 (sumAt l + 1):=by
   simpa only [span,Nat.zero_add,exact_population] using hr
 have hq:=selected (bin l) 0 (sumAt l+1) (sumAt l) r (Nat.le_refl _) h
 have hj : q.1 ≤ sumAt l:=Nat.le_of_lt_succ (by
   simpa only [Nat.zero_add] using hq.2.1)
 let a:=count (grid l) (left l) q.1
 let b:=count (grid l) (right l) (sumAt l-q.1)
 have e : q.2 < a*b:=hq.2.2
 have hb : 0 < b:=Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt e)
 have ha:=half_ok (alphabet l) (sumAt l) (left l) (left l) q.1 (q.2/b)
   (Nat.le_refl _) hj (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact e))
 have hd:=half_ok (alphabet l) (sumAt l) (left l) (right l) (sumAt l-q.1) (q.2%b)
   (split_shape l).2 (Nat.sub_le _ _) (Nat.mod_lt _ hb)
 let xs:=half (grid l) (alphabet l) (left l) q.1 (q.2/b)
 let ys:=half (grid l) (alphabet l) (right l) (sumAt l-q.1) (q.2%b)
 change OK _ _ _ (xs ++ ys)
 refine ⟨?_,?_,?_⟩
 · rw [List.length_append]
   exact (congrArg (· + ys.length) ha.length).trans
     ((congrArg (left l + ·) hd.length).trans (split_shape l).1)
 · intro x hx
   exact (List.mem_append.mp hx).elim (ha.bound x) (hd.bound x)
 · rw [List.sum_append]
   exact (congrArg (· + ys.sum) ha.sum).trans
     ((congrArg (q.1 + ·) hd.sum).trans (Nat.add_sub_of_le hj))
theorem judge_ok (l : Layer) (z : Answer) :
  OK (alphabet l) (lengthAt l) (sumAt l) (unrank l (rank l z)) :=
 unrank_ok l _ (Nat.mod_lt _ (wots_limits l).1)
end A156.Poly
end
section
noncomputable section
namespace A156.P2
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open scoped Classical
theorem link_assoc {X Y Z : Type} (p : Plan Query Answer X) (f : X→ Plan Query Answer Y) (g : Y→ Plan Query Answer Z) :
    link (link p f) g=link p (fun x=>link (f x) g):=by
  induction p with
  | done x=>rfl
  | ask q k ih=>simp only [link]; congr 1; funext a; exact ih a
structure QueryLayout where
 M_FTS : Nat
 saltQ : Query
 msgQ : Answer→ Nat→ Query
 isPlain : Query→ Prop
 isTopQ : Query→ Prop
 isFQ : Position→ Query→ Prop
 isTQ : Fin 3→ Position→ Query→ Prop
 isCov : Fin 4→ Position→ Query→ Prop
 saltQ_block : saltQ.1=0
 msgQ_block : ∀ salt s,(msgQ salt s).1=0
 msgQ_inj : ∀ salt s s', s < M_FTS → s' < M_FTS → msgQ salt s = msgQ salt s' → s = s'
 msg_ne_salt : ∀ salt s,msgQ salt s ≠ saltQ
 plain_ne_salt : ∀ q,isPlain q→ q ≠ saltQ
 top_ne_salt : ∀ q,isTopQ q→ q ≠ saltQ
 fq_ne_salt : ∀ p q,isFQ p q→ q ≠ saltQ
 tq_ne_salt : ∀ l p q,isTQ l p q→ q ≠ saltQ
 cov_ne_salt : ∀ l p q,isCov l p q→ q ≠ saltQ
 plain_ne_msg : ∀ salt s q,isPlain q→ q ≠ msgQ salt s
 top_ne_msg : ∀ salt s q,isTopQ q→ q ≠ msgQ salt s
 fq_ne_msg : ∀ salt s p q,isFQ p q→ q ≠ msgQ salt s
 tq_ne_msg : ∀ salt s l p q,isTQ l p q→ q ≠ msgQ salt s
 cov_ne_msg : ∀ salt s l p q,isCov l p q→ q ≠ msgQ salt s
 plain_not_top : ∀ q,isPlain q→ ¬ isTopQ q
 plain_not_fq : ∀ p q,isPlain q→ ¬ isFQ p q
 plain_not_tq : ∀ l p q,isPlain q→ ¬ isTQ l p q
 plain_not_cov : ∀ l p q,isPlain q→ ¬ isCov l p q
 top_not_fq : ∀ p q,isTopQ q→ ¬ isFQ p q
 top_not_tq : ∀ l p q,isTopQ q→ ¬ isTQ l p q
 top_not_cov : ∀ l p q,isTopQ q→ ¬ isCov l p q
 fq_not_tq : ∀ l p p' q, isFQ p q → ¬ isTQ l p' q
 fq_not_cov : ∀ l p p' q, isFQ p q → ¬ isCov l p' q
 tq_not_cov : ∀ l l' p p' q, isTQ l p q → ¬ isCov l' p' q
 cov_same_layer : ∀ l l' p p' q, isCov l p q → isCov l' p' q → l = l'
 cov_same_up : ∀ l p p' q, isCov l p q → isCov l p' q →
  p.f3=p'.f3∧(l.val < 3→ p.f2=p'.f2)∧(l.val < 2→ p.f1=p'.f1)
 tq_same_layer : ∀ l l' p p' q, isTQ l p q → isTQ l' p' q → l = l'
 tq_same_tree : ∀ l p p' q, isTQ l p q → isTQ l p' q →
  p.f3=p'.f3∧(l.val < 2→ p.f2=p'.f2)∧(l.val < 1→ p.f1=p'.f1)
 fq_same_pos : ∀ p p' q, isFQ p q → isFQ p' q →
  p.f3=p'.f3∧p.f2=p'.f2∧p.f1=p'.f1
def Mine (L : QueryLayout) (p : Position) (covLim tqLim : Nat) (q : Query) : Prop :=
 L.isPlain q∨L.isFQ p q ∨
 (∃ l : Fin 4,l.val < covLim∧L.isCov l p q) ∨
 (∃ l : Fin 3,l.val < tqLim∧L.isTQ l p q)
theorem mine_mono {L : QueryLayout} {p : Position} {c1 c2 t1 t2 : Nat}
    (hc : c1 ≤ c2) (ht : t1 ≤ t2) {q : Query} (h : Mine L p c1 t1 q) : Mine L p c2 t2 q:=by
  rcases h with h | h | ⟨l,hl,h⟩ | ⟨l,hl,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨l,by omega,h⟩))
  · exact .inr (.inr (.inr ⟨l,by omega,h⟩))
theorem not_mine_of_cov {L : QueryLayout} {p : Position} {l : Fin 4} {q : Query}
    (hq : L.isCov l p q) {c t : Nat} (hc : c ≤ l.val) : ¬ Mine L p c t q:=by
  rintro (h | h | ⟨l',hl',h⟩ | ⟨l',-,h⟩)
  · exact L.plain_not_cov l p q h hq
  · exact L.fq_not_cov l p p q h hq
  · have := L.cov_same_layer l l' p p q hq h
    subst this; omega
  · exact L.tq_not_cov l' l p p q h hq
theorem not_mine_of_tq {L : QueryLayout} {p : Position} {l : Fin 3} {q : Query}
    (hq : L.isTQ l p q) {c t : Nat} (ht : t ≤ l.val) : ¬ Mine L p c t q:=by
  rintro (h | h | ⟨l',-,h⟩ | ⟨l',hl',h⟩)
  · exact L.plain_not_tq l p q h hq
  · exact L.fq_not_tq l p p q h hq
  · exact L.tq_not_cov l l' p p q hq h
  · have := L.tq_same_layer l l' p p q hq h
    subst this; omega
def SubBal (L : QueryLayout) (xs0 : List World) (p : Position) (covLim tqLim : Nat) (xs : List World) : Prop :=
 ∀ q,Balanced xs0 q→ ¬ Mine L p covLim tqLim q→ Balanced xs q
theorem subBal_refl (L : QueryLayout) (xs0 : List World) (p : Position) (c t : Nat) :
  SubBal L xs0 p c t xs0:=fun _ hb _=>hb
theorem subBal_mono {L : QueryLayout} {xs0 xs : List World} {p : Position} {c1 c2 t1 t2 : Nat}
    (hc : c1 ≤ c2) (ht : t1 ≤ t2) (hs : SubBal L xs0 p c1 t1 xs) : SubBal L xs0 p c2 t2 xs :=
  fun q hb hnot=>hs q hb (fun hm=>hnot (mine_mono hc ht hm))
structure Inv (L : QueryLayout) (salt : Answer) (trial rej : Nat)
  (b3 : List (Fin 412)) (b2 : List (Fin 412 × Fin 512))
  (dl : List (Fin 412 × Fin 512 × Fin 992)) (xs : List World) : Prop where
 msg : ∀ s,trial ≤ s→ s < L.M_FTS→ Balanced xs (L.msgQ salt s)
 up : ∀ p,¬ Skip b3 b2 p→ ∀ l : Fin 4,2 ≤ l.val→ ∀ q,L.isCov l p q→ Balanced xs q
 low : ∀ p,¬ Skip b3 b2 p→ ¬ Old dl p→ ∀ l : Fin 4,l.val < 2→ ∀ q,L.isCov l p q→ Balanced xs q
 up2 : ∀ p,¬ Skip b3 b2 p→ ∀ l : Fin 3,1 ≤ l.val→ ∀ q,L.isTQ l p q→ Balanced xs q
 low2 : ∀ p,¬ Skip b3 b2 p→ ¬ Old dl p→ ∀ q,L.isTQ 0 p q∨L.isFQ p q→ Balanced xs q
 len : b3.length + b2.length ≤ rej
 old : dl.length ≤ rej
theorem Inv.after_digest {L : QueryLayout} {salt : Answer} {trial rej : Nat}
    {b3 : List (Fin 412)} {b2 : List (Fin 412 × Fin 512)}
    {dl : List (Fin 412 × Fin 512 × Fin 992)} {xs : List World}
    (h : Inv L salt trial rej b3 b2 dl xs) (ht : trial < L.M_FTS) (a : Answer) :
    Inv L salt (trial + 1) rej b3 b2 dl (filterP xs fun g=>g (L.msgQ salt trial)=a):=by
  refine ⟨?_,?_,?_,?_,?_,h.len,h.old⟩
  · intro s hs hlt
    have hne : L.msgQ salt trial ≠ L.msgQ salt s:=fun eq=>by
      have:=L.msgQ_inj salt trial s ht hlt eq; omega
    exact balanced_filterP_answer hne (h.msg s (by omega) hlt) a
  · intro p hp l hl q hq
    exact balanced_filterP_answer (fun eq=>L.cov_ne_msg salt trial l p q hq eq.symm) (h.up p hp l hl q hq) a
  · intro p hp hd l hl q hq
    exact balanced_filterP_answer (fun eq=>L.cov_ne_msg salt trial l p q hq eq.symm) (h.low p hp hd l hl q hq) a
  · intro p hp l hl q hq
    exact balanced_filterP_answer (fun eq=>L.tq_ne_msg salt trial l p q hq eq.symm) (h.up2 p hp l hl q hq) a
  · intro p hp hd q hq
    have hne : L.msgQ salt trial ≠ q:=fun eq=>by
      rcases hq with hq | hq
      · exact L.tq_ne_msg salt trial 0 p q hq eq.symm
      · exact L.fq_ne_msg salt trial p q hq eq.symm
    exact balanced_filterP_answer hne (h.low2 p hp hd q hq) a
theorem Inv.after_reject {L : QueryLayout} {salt : Answer} {trial rej : Nat}
    {b3 : List (Fin 412)} {b2 : List (Fin 412 × Fin 512)}
    {dl : List (Fin 412 × Fin 512 × Fin 992)} {xs0 xs : List World}
    (h : Inv L salt trial rej b3 b2 dl xs0) (g : Position) {l0 : Nat} (hl0 : l0 < 4)
    (hs : SubBal L xs0 g (l0 + 1) l0 xs) :
    ∃ dl',Inv L salt trial (rej + 1)
      (if l0=3 then g.f3 :: b3 else b3)
      (if l0 = 2 then (g.f3, g.f2) :: b2 else b2) dl' xs := by
  let b3' := if l0 = 3 then g.f3 :: b3 else b3
  let b2' := if l0 = 2 then (g.f3, g.f2) :: b2 else b2
  let dl' := if l0 < 2 then (g.f3, g.f2, g.f1) :: dl else dl
  have hback : ∀ p, ¬ Skip b3' b2' p →
      ¬ Skip b3 b2 p∧(l0=3→ p.f3 ≠ g.f3)∧(l0=2→ ¬ (p.f3=g.f3∧p.f2=g.f2)):=by
    intro p hp
    unfold Skip at hp ⊢
    have hp3 : p.f3 ∉ b3' := fun hm => hp (.inl hm)
    have hp2 : (p.f3, p.f2) ∉ b2' := fun hm => hp (.inr hm)
    refine ⟨?_,?_,?_⟩
    · rintro (h3 | h2)
      · apply hp3; dsimp only [b3']; split
        · exact List.mem_cons_of_mem _ h3
        · exact h3
      · apply hp2; dsimp only [b2']; split
        · exact List.mem_cons_of_mem _ h2
        · exact h2
    · intro h3 e
      apply hp3; dsimp only [b3']; rw [if_pos h3,e]; exact List.mem_cons_self ..
    · rintro h2 ⟨e3,e2⟩
      apply hp2; dsimp only [b2']; rw [if_pos h2,e3,e2]; exact List.mem_cons_self ..
  have hnew : ∀ p, ¬ Skip b3' b2' p → ¬ Old dl' p →
      ¬ Old dl p ∧ ¬ (p.f3=g.f3∧p.f2=g.f2∧p.f1=g.f1):=by
    intro p hp hd
    obtain ⟨-,hb3,hb2⟩:=hback p hp
    unfold Old at hd ⊢
    by_cases h2 : l0 < 2
    · dsimp only [dl'] at hd; rw [if_pos h2] at hd
      refine ⟨fun hm=>hd (List.mem_cons_of_mem _ hm),fun ⟨e3,e2,e1⟩ => ?_⟩
      rw [e3,e2,e1] at hd; exact hd (List.mem_cons_self ..)
    · dsimp only [dl'] at hd; rw [if_neg h2] at hd
      refine ⟨hd,fun ⟨e3,e2,_⟩ => ?_⟩
      by_cases h3 : l0=3
      · exact hb3 h3 e3
      · exact hb2 (by omega) ⟨e3,e2⟩
  refine ⟨dl',?_,?_,?_,?_,?_,?_,?_⟩
  · intro s h1 h2
    refine hs _ (h.msg s h1 h2) ?_
    rintro (hq | hq | ⟨l,-,hq⟩ | ⟨l,-,hq⟩)
    · exact L.plain_ne_msg salt s _ hq rfl
    · exact L.fq_ne_msg salt s g _ hq rfl
    · exact L.cov_ne_msg salt s l g _ hq rfl
    · exact L.tq_ne_msg salt s l g _ hq rfl
  · intro p hp l h2 q hq
    obtain ⟨hp0,hb3,hb2⟩:=hback p hp
    refine hs q (h.up p hp0 l h2 q hq) ?_
    rintro (h' | h' | ⟨l', hl', h'⟩ | ⟨l', -, h'⟩)
    · exact L.plain_not_cov l p q h' hq
    · exact L.fq_not_cov l g p q h' hq
    · have el := L.cov_same_layer l l' p g q hq h'
      subst el
      obtain ⟨s3,s2,-⟩:=L.cov_same_up l p g q hq h'
      by_cases h3 : l0=3
      · exact hb3 h3 s3
      · exact hb2 (by omega) ⟨s3,s2 (by omega)⟩
    · exact L.tq_not_cov l' l g p q h' hq
  · intro p hp hd l hl q hq
    obtain ⟨hd0,hne⟩:=hnew p hp hd
    refine hs q (h.low p (hback p hp).1 hd0 l hl q hq) ?_
    rintro (h' | h' | ⟨l', -, h'⟩ | ⟨l', -, h'⟩)
    · exact L.plain_not_cov l p q h' hq
    · exact L.fq_not_cov l g p q h' hq
    · have el := L.cov_same_layer l l' p g q hq h'
      subst el
      obtain ⟨s3,s2,s1⟩:=L.cov_same_up l p g q hq h'
      exact hne ⟨s3,s2 (by omega),s1 hl⟩
    · exact L.tq_not_cov l' l g p q h' hq
  · intro p hp l h1 q hq
    obtain ⟨hp0,hb3,hb2⟩:=hback p hp
    refine hs q (h.up2 p hp0 l h1 q hq) ?_
    rintro (h' | h' | ⟨l', -, h'⟩ | ⟨l', hl', h'⟩)
    · exact L.plain_not_tq l p q h' hq
    · exact L.fq_not_tq l g p q h' hq
    · exact L.tq_not_cov l l' p g q hq h'
    · have el := L.tq_same_layer l l' p g q hq h'
      subst el
      obtain ⟨s3,s2,-⟩:=L.tq_same_tree l p g q hq h'
      by_cases h3 : l0=3
      · exact hb3 h3 s3
      · exact hb2 (by omega) ⟨s3,s2 (by omega)⟩
  · intro p hp hd q hq
    obtain ⟨hd0,hne⟩:=hnew p hp hd
    refine hs q (h.low2 p (hback p hp).1 hd0 q hq) ?_
    rcases hq with hq | hq
    · rintro (h' | h' | ⟨l', -, h'⟩ | ⟨l', -, h'⟩)
      · exact L.plain_not_tq 0 p q h' hq
      · exact L.fq_not_tq 0 g p q h' hq
      · exact L.tq_not_cov 0 l' p g q hq h'
      · have el := L.tq_same_layer 0 l' p g q hq h'
        subst el
        obtain ⟨s3,s2,s1⟩:=L.tq_same_tree 0 p g q hq h'
        exact hne ⟨s3,s2 (by decide),s1 (by decide)⟩
    · rintro (h' | h' | ⟨l', -, h'⟩ | ⟨l', -, h'⟩)
      · exact L.plain_not_fq p q h' hq
      · exact hne (L.fq_same_pos p g q hq h')
      · exact L.fq_not_cov l' p g q hq h'
      · exact L.fq_not_tq l' p g q hq h'
  · have:=h.len
    by_cases h3 : l0=3
    · rw [if_pos h3,if_neg (by omega),List.length_cons]; omega
    · by_cases h2 : l0=2
      · rw [if_neg h3,if_pos h2,List.length_cons]; omega
      · rw [if_neg h3,if_neg h2]; omega
  · have:=h.old; dsimp only [dl']
    by_cases h2 : l0 < 2
    · rw [if_pos h2,List.length_cons]; omega
    · rw [if_neg h2]; omega
structure SignerSheet where
 z : Rat
 ZR : Rat
 rowBlocks : Fin 16→ Nat
 rowBound : Fin 16→ Rat
 Sr : Fin 4→ Rat
 pL : Fin 4→ Rat
 k : Fin 5→ Rat
 rejCap : Nat
 U : Nat→ Rat
 sibC : Fin 3→ Nat
 lvsC : Fin 3→ Nat
 opC : Nat
 rdC : Fin 3→ Nat
 ftsSearchExp : Fin 3→ Nat
 ftsHardPre : Nat
 treeSearchExp : Fin 3→ Nat
 treeHardPre : Fin 3→ Nat
 hz1 : 1 ≤ z
 hzZR : z ≤ ZR
 hrow : ∀ i : Fin 16,z ^ rowBlocks i ≤ rowBound i
 hSr_one : ∀ i : Fin 4,1 ≤ Sr i
 hpL_nn : ∀ i : Fin 4,0 ≤ pL i
 hk_nn : ∀ i : Fin 5,0 ≤ k i
 h_opC : opC ≤ rowBlocks 7
 h_sib : ∀ l : Fin 3,sibC l ≤ rowBlocks ⟨12 + l.val,by omega⟩
 h_fts_fresh : ∀ s : Fin 3,rdC s + (ftsSearchExp s + 1) ≤ rowBlocks ⟨1 + s.val,by omega⟩
 h_fts_rd_old : ∀ s : Fin 3,rdC s ≤ rowBlocks 15
 h_fts_hard : ftsHardPre + 1 ≤ rowBlocks 8
 h_tree_fresh : ∀ l : Fin 3,sibC l + lvsC l + (treeSearchExp l + 1) ≤ rowBlocks ⟨4 + l.val,by omega⟩
 h_tree_hard : ∀ l : Fin 3,sibC l + lvsC l + (treeHardPre l + 1) ≤ rowBlocks ⟨9 + l.val,by omega⟩
 hk0 : Sr 0 * Sr 1 * Sr 2 * Sr 3 * (rowBound 4 * rowBound 5 * rowBound 6 * rowBound 7) ≤ k 0
 hk1 :
  (rowBound 8 * rowBound 12 * pL 0) +
   Sr 0 * ((rowBound 9 * rowBound 13 * pL 1) +
    Sr 1 * rowBound 4 * ((rowBound 10 * rowBound 14 * pL 2) +
     Sr 2 * rowBound 5 * (rowBound 11 * pL 3))) ≤ k 1
 hk2 : rowBound 8 * rowBound 9 * Sr 2 * Sr 3 * (rowBound 5 * rowBound 6 * rowBound 7) ≤ k 2
 hk3 :
  rowBound 8 * (rowBound 12 +
   rowBound 9 * (rowBound 13 +
    (rowBound 10 * rowBound 14 * pL 2) +
    Sr 2 * rowBound 5 * (rowBound 11 * pL 3))) ≤ k 3
 hk4 :
  ((npos0 * 25 : Nat) : Rat) / (Z : Rat) * rowBound 1 +
  ((npos1 * 30 : Nat) : Rat) / (Z : Rat) * rowBound 2 +
  ((npos2 * 36 : Nat) : Rat) / (Z : Rat) * rowBound 3 ≤ k 4
 hU_one : ∀ j,j ≤ rejCap + 1→ 1 ≤ U j
 hU_step : ∀ j,j ≤ rejCap→
  ZR * ((1 - alpha) * U j +
   alpha * ((j : Rat) * ((6 : Rat) / (Z3 : Rat)) * U j +
    k 4 * (k 0 + k 1 * U (j + 1)) +
    (j : Rat) * ((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) *
     rowBound 15 * (k 2 + k 3 * U (j + 1)))) ≤ U j
namespace SignerSheet
def sib (S : SignerSheet) (l : Fin 4) : Rat :=
 if h : l.val < 3 then S.rowBound ⟨12 + l.val,by omega⟩ else 1
def zT (S : SignerSheet) (l : Fin 4) : Rat:=S.rowBound ⟨4 + l.val,by omega⟩
def zC (S : SignerSheet) (l : Fin 4) : Rat:=S.rowBound ⟨8 + l.val,by omega⟩
def fFail (S : SignerSheet) (l : Fin 4) : Rat:=S.zC l * S.sib l * S.pL l
def nextSibC (S : SignerSheet) (l : Fin 3) : Nat :=
 if h : l.val < 2 then S.sibC ⟨l.val + 1,by omega⟩ else 0
theorem hz0 (S : SignerSheet) : 0 ≤ S.z:=Rat.le_trans (by decide) S.hz1
theorem hZR1 (S : SignerSheet) : 1 ≤ S.ZR:=Rat.le_trans S.hz1 S.hzZR
theorem hZR0 (S : SignerSheet) : 0 ≤ S.ZR:=Rat.le_trans (by decide) S.hZR1
theorem hrow_one (S : SignerSheet) (i : Fin 16) : 1 ≤ S.rowBound i :=
 Rat.le_trans (rat_one_le_pow S.hz1 _) (S.hrow i)
theorem hrow_nn (S : SignerSheet) (i : Fin 16) : 0 ≤ S.rowBound i :=
 Rat.le_trans (by decide) (S.hrow_one i)
theorem hSr_nn (S : SignerSheet) (i : Fin 4) : 0 ≤ S.Sr i :=
 Rat.le_trans (by decide) (S.hSr_one i)
theorem hsib_one (S : SignerSheet) (l : Fin 4) : 1 ≤ S.sib l:=by
 unfold sib; split
 · exact S.hrow_one _
 · exact Rat.le_refl
theorem hsib_nn (S : SignerSheet) (l : Fin 4) : 0 ≤ S.sib l :=
 Rat.le_trans (by decide) (S.hsib_one l)
theorem hzT_nn (S : SignerSheet) (l : Fin 4) : 0 ≤ S.zT l:=S.hrow_nn _
theorem hzC_nn (S : SignerSheet) (l : Fin 4) : 0 ≤ S.zC l:=S.hrow_nn _
theorem hfFail_nn (S : SignerSheet) (l : Fin 4) : 0 ≤ S.fFail l :=
 Rat.mul_nonneg (Rat.mul_nonneg (S.hzC_nn l) (S.hsib_nn l)) (S.hpL_nn l)
theorem hU_nn (S : SignerSheet) {j : Nat} (hj : j ≤ S.rejCap + 1) : 0 ≤ S.U j :=
  Rat.le_trans (by decide) (S.hU_one j hj)
theorem z_nextSib_le (S : SignerSheet) (l : Fin 3) :
   S.z ^ S.nextSibC l ≤ S.sib ⟨l.val + 1,by omega⟩:=by
 unfold nextSibC sib
 by_cases h : l.val < 2
 · have h3 : l.val + 1 < 3 := by omega
   rw [dif_pos h,dif_pos h3]
   have hle:=S.h_sib ⟨l.val + 1,by omega⟩
   exact Rat.le_trans (rat_pow_mono_exp S.hz1 hle) (S.hrow _)
 · have h3 : ¬ (l.val + 1 < 3) := by omega
   rw [dif_neg h,dif_neg h3,Rat.pow_zero]
   exact Rat.le_refl
theorem z_sib0_le (S : SignerSheet) : S.z ^ S.sibC 0 ≤ S.sib 0:=by
 unfold sib; rw [dif_pos (by decide)]
 exact Rat.le_trans (rat_pow_mono_exp S.hz1 (S.h_sib 0)) (S.hrow 12)
def up2 (S : SignerSheet) (X : Rat) : Rat :=
 S.Sr 3 * S.zT 2 * S.zT 3 + S.fFail 3 * X
end SignerSheet
structure SignerImpl (L : QueryLayout) where
 TopState : Type
 SibOut : Type
 RoundsOut : Type
 LeavesOut : Type
 OfferOut : Type
 topTree : Plan Query Answer (Option TopState)
 targetOf : TopState→ Target
 sibPlan : TopState→ Position→ Fin 3→ Plan Query Answer SibOut
 ftsRounds : Position→ SibOut→ Plan Query Answer RoundsOut
 ftsSearch : Position→ SibOut→ RoundsOut→ Plan Query Answer (Option OfferOut)
 ftsRepeatQ : Position→ OfferOut→ Query
 treeLeaves : TopState→ Position→ Fin 3→ SibOut→ SibOut→ OfferOut→ Answer→ Plan Query Answer LeavesOut
 treeSearch : TopState→ Position→ Fin 3→ LeavesOut→ Plan Query Answer (Option OfferOut)
 treeRepeatQ : Position→ Fin 3→ OfferOut→ Query
 topOpen : TopState→ Position→ OfferOut→ Answer→ Plan Query Answer Unit
 keygenRoot : TopState→ Query
namespace SignerImpl
end SignerImpl
end A156.P2
end
end
section
noncomputable section
namespace A156.P2
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
abbrev BUDGET_SIGN : Nat:=3744996
abbrev BUDGET_KEYGEN : Nat:=395263
abbrev TARGET_MGF : Nat:=65536
abbrev REJ_CAP : Nat:=25
abbrev FUEL_LIMIT : Nat:=67108864
abbrev KEYGEN_TOP_BLOCKS : Nat:=394954
abbrev zSignHiNum : Nat:=0x1000031af0c2a228eb560
abbrev zKeyHiNum : Nat:=0x10001d6be98a2b0a7fc3e
def zSignHi : Rat:=(zSignHiNum : Rat) / (BASE_SCALE : Rat)
def zKeyHi : Rat:=(zKeyHiNum : Rat) / (BASE_SCALE : Rat)
def a156ZR : Rat:=(2000005922777 : Rat) / (2000000000000 : Rat)
theorem zSignHi_ge_one : (1 : Rat) ≤ zSignHi:=by decide +kernel
theorem zSignHi_nonneg : (0 : Rat) ≤ zSignHi:=by decide +kernel
theorem zKeyHi_ge_one : (1 : Rat) ≤ zKeyHi:=by decide +kernel
theorem zKeyHi_nonneg : (0 : Rat) ≤ zKeyHi:=by decide +kernel
theorem zSignHi_le_ZR : zSignHi ≤ a156ZR:=by decide +kernel
theorem zSignHi_ge_budget : (TARGET_MGF : Rat) ≤ zSignHi ^ BUDGET_SIGN:=by
 have h:=le_pow_of_dyadicLo (b:=zSignHi) (base:=zSignHiNum) (n:=BUDGET_SIGN)
  (tn:=TARGET_MGF) (td:=1) Rat.le_refl (by decide) (by decide +kernel)
 have h1 : (TARGET_MGF : Rat) / ((1 : Nat) : Rat)=(TARGET_MGF : Rat):=by decide +kernel
 rwa [h1] at h
theorem zKeyHi_ge_budget : (TARGET_MGF : Rat) ≤ zKeyHi ^ BUDGET_KEYGEN:=by
 have h:=le_pow_of_dyadicLo (b:=zKeyHi) (base:=zKeyHiNum) (n:=BUDGET_KEYGEN)
  (tn:=TARGET_MGF) (td:=1) Rat.le_refl (by decide) (by decide +kernel)
 have h1 : (TARGET_MGF : Rat) / ((1 : Nat) : Rat)=(TARGET_MGF : Rat):=by decide +kernel
 rwa [h1] at h
theorem zKeyHi_keygen_lt : zKeyHi ^ (KEYGEN_TOP_BLOCKS + 1) < (TARGET_MGF : Rat):=by
 have h:=pow_lt_of_dyadicUp (b:=zKeyHi) (base:=zKeyHiNum) (n:=KEYGEN_TOP_BLOCKS + 1)
  (tn:=TARGET_MGF) (td:=1) zKeyHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 have h1 : (TARGET_MGF : Rat) / ((1 : Nat) : Rat)=(TARGET_MGF : Rat):=by decide +kernel
 rwa [h1] at h
theorem zKeyHi_keygen_le : zKeyHi ^ (KEYGEN_TOP_BLOCKS + 1) ≤ (TARGET_MGF : Rat) :=
 Rat.le_of_lt zKeyHi_keygen_lt
def a156RowBlocks (i : Fin 16) : Nat :=
 match i.val with
 | 0=>394921
 | 1=>763136
 | 2=>782407
 | 3=>819908
 | 4=>615609
 | 5=>969757
 | 6=>610898
 | 7=>931
 | 8=>806793
 | 9=>1643479
 | 10=>2131412
 | 11=>2337878
 | 12=>1140
 | 13=>952
 | 14=>1140
 | 15=>807615
 | _=>0
def a156RowBound (i : Fin 16) : Rat :=
 match i.val with
 | 0=>(161020874589 : Rat) / (50000000000 : Rat)
 | 1=>(239561755237 : Rat) / (25000000000 : Rat)
 | 2=>(40580940781 : Rat) / (4000000000 : Rat)
 | 3=>(1133685421897 : Rat) / (100000000000 : Rat)
 | 4=>(309536173149 : Rat) / (50000000000 : Rat)
 | 5=>(1766912261317 : Rat) / (100000000000 : Rat)
 | 6=>(610495597657 : Rat) / (100000000000 : Rat)
 | 7=>(100276084859 : Rat) / (100000000000 : Rat)
 | 8=>(272624716609 : Rat) / (25000000000 : Rat)
 | 9=>(12992602392623 : Rat) / (100000000000 : Rat)
 | 10=>(27555104998631 : Rat) / (50000000000 : Rat)
 | 11=>(10157111628529 : Rat) / (10000000000 : Rat)
 | 12=>(5016908389 : Rat) / (5000000000 : Rat)
 | 13=>(100282321119 : Rat) / (100000000000 : Rat)
 | 14=>(5016908389 : Rat) / (5000000000 : Rat)
 | 15=>(1093156651279 : Rat) / (100000000000 : Rat)
 | _=>1
def a156Sr (i : Fin 4) : Rat :=
 match i.val with
 | 0=>(119326391737 : Rat) / (100000000000 : Rat)
 | 1=>(114337646173 : Rat) / (100000000000 : Rat)
 | 2=>(4588016663 : Rat) / (4000000000 : Rat)
 | 3=>(120255429619 : Rat) / (100000000000 : Rat)
 | _=>1
def a156pL (i : Fin 4) : Rat :=
 match i.val with
 | 0=>(0x20000000000000000001 : Rat) / (0x1000000000000000000000000 : Rat)
 | 1=>(0x2000000000000000001 : Rat) / (0x1000000000000000000000000 : Rat)
 | 2=>(0x100000000000000001 : Rat) / (0x1000000000000000000000000 : Rat)
 | 3=>(0x4000000000000001 : Rat) / (0x1000000000000000000000000 : Rat)
 | _=>0
def a156Affine (i : Fin 5) : Rat :=
 match i.val with
 | 0=>(126017755461151 : Rat) / (100000000000 : Rat)
 | 1=>(1673083 : Rat) / (25000000000 : Rat)
 | 2=>(5284768343725751 : Rat) / (25000000000 : Rat)
 | 3=>(3579470859793 : Rat) / (2500000000 : Rat)
 | 4=>(976715714983 : Rat) / (100000000000 : Rat)
 | _=>0
def a156SibC (i : Fin 3) : Nat :=
 match i.val with
 | 0=>1140
 | 1=>952
 | 2=>1140
 | _=>0
def a156LvsC (i : Fin 3) : Nat :=
 match i.val with
 | 0=>580620
 | 1=>939712
 | 2=>580620
 | _=>0
def a156RdC (i : Fin 3) : Nat :=
 match i.val with
 | 0=>753135
 | 1=>771295
 | 2=>807615
 | _=>0
def a156FtsSearchExp (i : Fin 3) : Nat :=
 match i.val with
 | 0=>10000
 | 1=>11111
 | 2=>12292
 | _=>0
def a156TreeSearchExp (i : Fin 3) : Nat :=
 match i.val with
 | 0=>33848
 | 1=>29092
 | 2=>29137
 | _=>0
def a156TreeHardPre (i : Fin 3) : Nat :=
 match i.val with
 | 0=>1061718
 | 1=>1190747
 | 2=>1756117
 | _=>0
abbrev a156OpC : Nat:=931
abbrev a156FtsHardPre : Nat:=806792
def a156U : Nat→ Rat
 | 0=>(20350062988791 : Rat) / (1000000000 : Rat)
 | 1=>(20447463456443 : Rat) / (1000000000 : Rat)
 | 2=>(2568225087449 : Rat) / (125000000 : Rat)
 | 3=>(5161272075137 : Rat) / (250000000 : Rat)
 | 4=>(20745340105521 : Rat) / (1000000000 : Rat)
 | 5=>(10423285115529 : Rat) / (500000000 : Rat)
 | 6=>(837951722827 : Rat) / (40000000 : Rat)
 | 7=>(21052023301689 : Rat) / (1000000000 : Rat)
 | 8=>(21156275892243 : Rat) / (1000000000 : Rat)
 | 9=>(425231322171 : Rat) / (20000000 : Rat)
 | 10=>(427358190447 : Rat) / (20000000 : Rat)
 | 11=>(671103813081 : Rat) / (31250000 : Rat)
 | 12=>(4316763960671 : Rat) / (200000000 : Rat)
 | 13=>(10846709705999 : Rat) / (500000000 : Rat)
 | 14=>(2725517214697 : Rat) / (125000000 : Rat)
 | 15=>(43831983879 : Rat) / (2000000 : Rat)
 | 16=>(881159986099 : Rat) / (40000000 : Rat)
 | 17=>(11071589397857 : Rat) / (500000000 : Rat)
 | 18=>(5564636920609 : Rat) / (250000000 : Rat)
 | 19=>(22375125009669 : Rat) / (1000000000 : Rat)
 | 20=>(562323246709 : Rat) / (25000000 : Rat)
 | 21=>(4522396350737 : Rat) / (200000000 : Rat)
 | 22=>(22732300552811 : Rat) / (1000000000 : Rat)
 | 23=>(22853902240997 : Rat) / (1000000000 : Rat)
 | 24=>(44875041048 : Rat) / (1953125 : Rat)
 | 25=>(11481094579683 : Rat) / (500000000 : Rat)
 | 26=>(1 : Rat) / (1 : Rat)
 | _=>1
theorem a156Row_le (i : Fin 16) : zSignHi ^ a156RowBlocks i ≤ a156RowBound i:=by
 rcases i with ⟨i,hi⟩
 match i with
 | 0=>exact pow_le_of_dyadicUp (n:=394921) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 1=>exact pow_le_of_dyadicUp (n:=763136) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 2=>exact pow_le_of_dyadicUp (n:=782407) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 3=>exact pow_le_of_dyadicUp (n:=819908) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 4=>exact pow_le_of_dyadicUp (n:=615609) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 5=>exact pow_le_of_dyadicUp (n:=969757) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 6=>exact pow_le_of_dyadicUp (n:=610898) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 7=>exact pow_le_of_dyadicUp (n:=931) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 8=>exact pow_le_of_dyadicUp (n:=806793) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 9=>exact pow_le_of_dyadicUp (n:=1643479) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 10=>exact pow_le_of_dyadicUp (n:=2131412) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 11=>exact pow_le_of_dyadicUp (n:=2337878) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 12=>exact pow_le_of_dyadicUp (n:=1140) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 13=>exact pow_le_of_dyadicUp (n:=952) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 14=>exact pow_le_of_dyadicUp (n:=1140) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | 15=>exact pow_le_of_dyadicUp (n:=807615) zSignHi_nonneg Rat.le_refl (by decide) (by decide +kernel)
 | _ + 16=>omega
theorem a156U_one : ∀ j,j ≤ REJ_CAP + 1→ (1 : Rat) ≤ a156U j
 | 0,_=>by decide +kernel
 | 1,_=>by decide +kernel
 | 2,_=>by decide +kernel
 | 3,_=>by decide +kernel
 | 4,_=>by decide +kernel
 | 5,_=>by decide +kernel
 | 6,_=>by decide +kernel
 | 7,_=>by decide +kernel
 | 8,_=>by decide +kernel
 | 9,_=>by decide +kernel
 | 10,_=>by decide +kernel
 | 11,_=>by decide +kernel
 | 12,_=>by decide +kernel
 | 13,_=>by decide +kernel
 | 14,_=>by decide +kernel
 | 15,_=>by decide +kernel
 | 16,_=>by decide +kernel
 | 17,_=>by decide +kernel
 | 18,_=>by decide +kernel
 | 19,_=>by decide +kernel
 | 20,_=>by decide +kernel
 | 21,_=>by decide +kernel
 | 22,_=>by decide +kernel
 | 23,_=>by decide +kernel
 | 24,_=>by decide +kernel
 | 25,_=>by decide +kernel
 | 26,_=>by decide +kernel
 | _ + 27,h=>by dsimp only [REJ_CAP] at h; omega
theorem a156U_step : ∀ j,j ≤ REJ_CAP→
  a156ZR * ((1 - alpha) * a156U j +
   alpha * ((j : Rat) * ((6 : Rat) / (Z3 : Rat)) * a156U j +
    a156Affine 4 * (a156Affine 0 + a156Affine 1 * a156U (j + 1)) +
    (j : Rat) * ((6 : Rat) / (Z3 : Rat)) * ((6 : Rat) / ((512 * Z1 : Nat) : Rat)) *
     a156RowBound 15 * (a156Affine 2 + a156Affine 3 * a156U (j + 1)))) ≤ a156U j
 | 0,_=>by unfold alpha; decide +kernel
 | 1,_=>by unfold alpha; decide +kernel
 | 2,_=>by unfold alpha; decide +kernel
 | 3,_=>by unfold alpha; decide +kernel
 | 4,_=>by unfold alpha; decide +kernel
 | 5,_=>by unfold alpha; decide +kernel
 | 6,_=>by unfold alpha; decide +kernel
 | 7,_=>by unfold alpha; decide +kernel
 | 8,_=>by unfold alpha; decide +kernel
 | 9,_=>by unfold alpha; decide +kernel
 | 10,_=>by unfold alpha; decide +kernel
 | 11,_=>by unfold alpha; decide +kernel
 | 12,_=>by unfold alpha; decide +kernel
 | 13,_=>by unfold alpha; decide +kernel
 | 14,_=>by unfold alpha; decide +kernel
 | 15,_=>by unfold alpha; decide +kernel
 | 16,_=>by unfold alpha; decide +kernel
 | 17,_=>by unfold alpha; decide +kernel
 | 18,_=>by unfold alpha; decide +kernel
 | 19,_=>by unfold alpha; decide +kernel
 | 20,_=>by unfold alpha; decide +kernel
 | 21,_=>by unfold alpha; decide +kernel
 | 22,_=>by unfold alpha; decide +kernel
 | 23,_=>by unfold alpha; decide +kernel
 | 24,_=>by unfold alpha; decide +kernel
 | 25,_=>by unfold alpha; decide +kernel
 | _ + 26,h=>by dsimp only [REJ_CAP] at h; omega
def a156Sheet : SignerSheet where
 z:=zSignHi
 ZR:=a156ZR
 rowBlocks:=a156RowBlocks
 rowBound:=a156RowBound
 Sr:=a156Sr
 pL:=a156pL
 k:=a156Affine
 rejCap:=REJ_CAP
 U:=a156U
 sibC:=a156SibC
 lvsC:=a156LvsC
 opC:=a156OpC
 rdC:=a156RdC
 ftsSearchExp:=a156FtsSearchExp
 ftsHardPre:=a156FtsHardPre
 treeSearchExp:=a156TreeSearchExp
 treeHardPre:=a156TreeHardPre
 hz1:=zSignHi_ge_one
 hzZR:=zSignHi_le_ZR
 hrow:=a156Row_le
 hSr_one:=fun ⟨i,hi⟩=>by match i with | 0=>dsimp only [a156Sr]; decide +kernel | 1=>dsimp only [a156Sr]; decide +kernel | 2=>dsimp only [a156Sr]; decide +kernel | 3=>dsimp only [a156Sr]; decide +kernel | _ + 4=>omega
 hpL_nn:=fun ⟨i,hi⟩=>by match i with | 0=>dsimp only [a156pL]; decide +kernel | 1=>dsimp only [a156pL]; decide +kernel | 2=>dsimp only [a156pL]; decide +kernel | 3=>dsimp only [a156pL]; decide +kernel | _ + 4=>omega
 hk_nn:=fun ⟨i,hi⟩=>by match i with | 0=>dsimp only [a156Affine]; decide +kernel | 1=>dsimp only [a156Affine]; decide +kernel | 2=>dsimp only [a156Affine]; decide +kernel | 3=>dsimp only [a156Affine]; decide +kernel | 4=>dsimp only [a156Affine]; decide +kernel | _ + 5=>omega
 h_opC:=by decide
 h_sib:=fun ⟨i,hi⟩=>by match i with | 0=>dsimp only [a156SibC,a156RowBlocks]; decide | 1=>dsimp only [a156SibC,a156RowBlocks]; decide | 2=>dsimp only [a156SibC,a156RowBlocks]; decide | _ + 3=>omega
 h_fts_fresh:=fun ⟨i,hi⟩=>by match i with | 0=>dsimp only [a156RdC,a156FtsSearchExp,a156RowBlocks]; decide | 1=>dsimp only [a156RdC,a156FtsSearchExp,a156RowBlocks]; decide | 2=>dsimp only [a156RdC,a156FtsSearchExp,a156RowBlocks]; decide | _ + 3=>omega
 h_fts_rd_old:=fun ⟨i,hi⟩=>by match i with | 0=>dsimp only [a156RdC,a156RowBlocks]; decide | 1=>dsimp only [a156RdC,a156RowBlocks]; decide | 2=>dsimp only [a156RdC,a156RowBlocks]; decide | _ + 3=>omega
 h_fts_hard:=by decide
 h_tree_fresh:=fun ⟨i,hi⟩=>by match i with | 0=>dsimp only [a156SibC,a156LvsC,a156TreeSearchExp,a156RowBlocks]; decide | 1=>dsimp only [a156SibC,a156LvsC,a156TreeSearchExp,a156RowBlocks]; decide | 2=>dsimp only [a156SibC,a156LvsC,a156TreeSearchExp,a156RowBlocks]; decide | _ + 3=>omega
 h_tree_hard:=fun ⟨i,hi⟩=>by match i with | 0=>dsimp only [a156SibC,a156LvsC,a156TreeHardPre,a156RowBlocks]; decide | 1=>dsimp only [a156SibC,a156LvsC,a156TreeHardPre,a156RowBlocks]; decide | 2=>dsimp only [a156SibC,a156LvsC,a156TreeHardPre,a156RowBlocks]; decide | _ + 3=>omega
 hk0:=by decide +kernel
 hk1:=by decide +kernel
 hk2:=by decide +kernel
 hk3:=by decide +kernel
 hk4:=by decide +kernel
 hU_one:=a156U_one
 hU_step:=a156U_step
theorem a156_moment_le :
  a156Sheet.rowBound 0 * a156Sheet.ZR * a156Sheet.U 0 ≤ (TARGET_MGF : Rat):=by
 decide +kernel
def oneBlock (x : Nat) : Query:=⟨0,BitVec.ofNat 512 x⟩
def saltOfAns (a : Answer) : BitVec 97 := a.extractLsb' 0 97
def saltStep (r : BitVec 97) (i : Nat) : BitVec 97:=r + BitVec.ofNat 97 i
def wireSecretMsg (k : BitVec 128) (m : BitVec 256) : Query :=
 oneBlock (2 + k.toNat * 2 ^ 64 + m.toNat * 2 ^ 192)
def wireHashMsg (r : BitVec 97) (m : BitVec 256) : Query :=
 oneBlock (3 + r.toNat * 2 ^ 64 + m.toNat * 2 ^ 192)
def posWord (p : Position) : Nat :=
 p.f0.val + p.f1.val * 2 ^ 9 + p.f2.val * 2 ^ 19 + p.f3.val * 2 ^ 28
def leafAtPos (p : Position) (l : Fin 4) : Nat :=
 match l.val with
 | 0=>p.f0.val
 | 1=>p.f1.val
 | 2=>p.f2.val
 | _=>p.f3.val
def treeAtPos (p : Position) (l : Fin 4) : Nat :=
 match l.val with
 | 0=>p.f1.val + 1024 * p.f2.val + 524288 * p.f3.val
 | 1=>p.f2.val + 512 * p.f3.val
 | 2=>p.f3.val
 | _=>0
def qTag (q : Query) : Nat:=q.2.toNat % 256
def qKind (q : Query) : Nat:=(q.2.toNat / 2 ^ 8) % 16
def qLayer (q : Query) : Nat:=(q.2.toNat / 2 ^ 12) % 16
def qWotsLeaf (q : Query) : Nat:=(q.2.toNat / 2 ^ 12) % 4096
def qTree (q : Query) : Nat:=(q.2.toNat / 2 ^ 64) % 2 ^ 64
private theorem wireSecretMsg_val (k : BitVec 128) (m : BitVec 256) :
  (wireSecretMsg k m).2.toNat=2 + k.toNat * 2 ^ 64 + m.toNat * 2 ^ 192:=by
 change (BitVec.ofNat 512 _).toNat=_
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
 have hk:=k.isLt; have hm:=m.isLt; omega
private theorem wireHashMsg_val (r : BitVec 97) (m : BitVec 256) :
  (wireHashMsg r m).2.toNat=3 + r.toNat * 2 ^ 64 + m.toNat * 2 ^ 192:=by
 change (BitVec.ofNat 512 _).toNat=_
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
 have hr:=r.isLt; have hm:=m.isLt; omega
private theorem wireSecretMsg_tag (k : BitVec 128) (m : BitVec 256) :
  qTag (wireSecretMsg k m)=2:=by
 unfold qTag; rw [wireSecretMsg_val]; omega
private theorem wireHashMsg_tag (r : BitVec 97) (m : BitVec 256) :
  qTag (wireHashMsg r m)=3:=by
 unfold qTag; rw [wireHashMsg_val]; omega
private theorem saltStep_inj (r : BitVec 97) {i j : Nat} (hi : i < FUEL_LIMIT) (hj : j < FUEL_LIMIT)
    (e : saltStep r i=saltStep r j) : i=j:=by
  unfold saltStep at e
  have h:=(BitVec.add_right_inj r).mp e
  have k:=congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at k
  dsimp only [FUEL_LIMIT] at hi hj
  omega
def a156QueryLayout (k : BitVec 128) (m : BitVec 256) : QueryLayout where
 M_FTS:=FUEL_LIMIT
 saltQ:=wireSecretMsg k m
 msgQ:=fun salt s=>wireHashMsg (saltStep (saltOfAns salt) s) m
 isPlain:=fun q=>qTag q=1∨(qTag q=0∧qKind q < 3)
 isTopQ:=fun q=>qTag q=0∧qKind q=3∧qLayer q=3
 isFQ:=fun p q=>qTag q=0∧qKind q=4∧qTree q=posWord p
 isTQ:=fun l p q=>qTag q=0∧qKind q=3∧qLayer q=l.val∧qTree q=treeAtPos p ⟨l.val,by omega⟩
 isCov:=fun l p q=>qTag q=4∧qKind q=l.val∧qWotsLeaf q=leafAtPos p l∧qTree q=treeAtPos p l
 saltQ_block:=rfl
 msgQ_block:=fun _ _=>rfl
 msgQ_inj := fun salt s s' hs hs' eq => by
  have hv:=congrArg (fun q : Query=>q.2.toNat) eq
  rw [wireHashMsg_val,wireHashMsg_val] at hv
  have hr1:=(saltStep (saltOfAns salt) s).isLt
  have hr2:=(saltStep (saltOfAns salt) s').isLt
  have heq : saltStep (saltOfAns salt) s = saltStep (saltOfAns salt) s' :=
   BitVec.eq_of_toNat_eq (by omega)
  exact saltStep_inj (saltOfAns salt) hs hs' heq
 msg_ne_salt:=fun salt s eq=>by
  have ht:=congrArg qTag eq
  rw [wireHashMsg_tag,wireSecretMsg_tag] at ht; omega
 plain_ne_salt:=fun q h eq=>by
  subst eq; have:=wireSecretMsg_tag k m; rcases h with h | ⟨h,_⟩ <;> omega
 top_ne_salt:=fun q h eq=>by
  subst eq; have:=wireSecretMsg_tag k m; omega
 fq_ne_salt:=fun p q h eq=>by
  subst eq; have:=wireSecretMsg_tag k m; omega
 tq_ne_salt:=fun l p q h eq=>by
  subst eq; have:=wireSecretMsg_tag k m; omega
 cov_ne_salt:=fun l p q h eq=>by
  subst eq; have:=wireSecretMsg_tag k m; omega
 plain_ne_msg:=fun salt s q h eq=>by
  subst eq; have:=wireHashMsg_tag (saltStep (saltOfAns salt) s) m; rcases h with h | ⟨h,_⟩ <;> omega
 top_ne_msg:=fun salt s q h eq=>by
  subst eq; have:=wireHashMsg_tag (saltStep (saltOfAns salt) s) m; omega
 fq_ne_msg:=fun salt s p q h eq=>by
  subst eq; have:=wireHashMsg_tag (saltStep (saltOfAns salt) s) m; omega
 tq_ne_msg:=fun salt s l p q h eq=>by
  subst eq; have:=wireHashMsg_tag (saltStep (saltOfAns salt) s) m; omega
 cov_ne_msg:=fun salt s l p q h eq=>by
  subst eq; have:=wireHashMsg_tag (saltStep (saltOfAns salt) s) m; omega
 plain_not_top:=fun q h1 h2=>by rcases h1 with h1 | ⟨h1,h1'⟩ <;> omega
 plain_not_fq:=fun p q h1 h2=>by rcases h1 with h1 | ⟨h1,h1'⟩ <;> omega
 plain_not_tq:=fun l p q h1 h2=>by rcases h1 with h1 | ⟨h1,h1'⟩ <;> omega
 plain_not_cov:=fun l p q h1 h2=>by rcases h1 with h1 | ⟨h1,h1'⟩ <;> omega
 top_not_fq:=fun p q h1 h2=>by omega
 top_not_tq:=fun l p q h1 h2=>by have:=l.isLt; omega
 top_not_cov:=fun l p q h1 h2=>by omega
 fq_not_tq := fun l p p' q h1 h2 => by omega
 fq_not_cov := fun l p p' q h1 h2 => by omega
 tq_not_cov := fun l l' p p' q h1 h2 => by omega
 cov_same_layer := fun l l' p p' q h1 h2 => Fin.ext (by omega)
 cov_same_up := fun ⟨l, hl⟩ p p' q h1 h2 => by
  have hlf : leafAtPos p ⟨l, hl⟩ = leafAtPos p' ⟨l, hl⟩ := by omega
  have htr : treeAtPos p ⟨l, hl⟩ = treeAtPos p' ⟨l, hl⟩ := by omega
  have a0:=p.f0.isLt; have a1:=p.f1.isLt; have a2:=p.f2.isLt; have a3:=p.f3.isLt
  have b0:=p'.f0.isLt; have b1:=p'.f1.isLt; have b2:=p'.f2.isLt; have b3:=p'.f3.isLt
  match l with
  | 0 =>
   simp only [treeAtPos] at htr
   exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun _=>Fin.ext (by omega)⟩
  | 1 =>
   simp only [leafAtPos,treeAtPos] at hlf htr
   exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun _=>Fin.ext (by omega)⟩
  | 2 =>
   simp only [leafAtPos,treeAtPos] at hlf htr
   exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun h=>by dsimp only at h; omega⟩
  | 3 =>
   simp only [leafAtPos] at hlf
   exact ⟨Fin.ext (by omega),fun h=>by dsimp only at h; omega,fun h=>by dsimp only at h; omega⟩
  | _ + 4=>omega
 tq_same_layer := fun l l' p p' q h1 h2 => Fin.ext (by omega)
 tq_same_tree := fun ⟨l, hl⟩ p p' q h1 h2 => by
  have a1:=p.f1.isLt; have a2:=p.f2.isLt; have a3:=p.f3.isLt
  have b1:=p'.f1.isLt; have b2:=p'.f2.isLt; have b3:=p'.f3.isLt
  match l with
  | 0 =>
   have htr : treeAtPos p ⟨0, by decide⟩ = treeAtPos p' ⟨0, by decide⟩ := h1.2.2.2.symm.trans h2.2.2.2
   simp only [treeAtPos] at htr
   exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun _=>Fin.ext (by omega)⟩
  | 1 =>
   have htr : treeAtPos p ⟨1, by decide⟩ = treeAtPos p' ⟨1, by decide⟩ := h1.2.2.2.symm.trans h2.2.2.2
   simp only [treeAtPos] at htr
   exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun h=>by dsimp only at h; omega⟩
  | 2 =>
   have htr : treeAtPos p ⟨2, by decide⟩ = treeAtPos p' ⟨2, by decide⟩ := h1.2.2.2.symm.trans h2.2.2.2
   simp only [treeAtPos] at htr
   exact ⟨Fin.ext (by omega),fun h=>by dsimp only at h; omega,fun h=>by dsimp only at h; omega⟩
  | _ + 3=>omega
 fq_same_pos := fun p p' q h1 h2 => by
  have hw : posWord p = posWord p' := by omega
  unfold posWord at hw
  have a0:=p.f0.isLt; have a1:=p.f1.isLt; have a2:=p.f2.isLt; have a3:=p.f3.isLt
  have b0:=p'.f0.isLt; have b1:=p'.f1.isLt; have b2:=p'.f2.isLt; have b3:=p'.f3.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩
end A156.P2
end
end
section
noncomputable section
namespace A156.Sums
open A156.Frequency A156.Counts
open scoped Classical
variable {A B : Type}
def sum (xs : List A) (f : A→ Nat):=(xs.map f).sum
theorem zero (xs : List A) : sum xs (fun _ ↦ 0)=0:=by
 induction xs <;> simp_all [sum]
theorem le (xs : List A) (f g : A→ Nat) (h : ∀ x ∈ xs,f x ≤ g x) :
  sum xs f ≤ sum xs g:=by
 induction xs with
 | nil=>exact Nat.le_refl _
 | cons a xs ih =>
  obtain ⟨head,tail⟩:=List.forall_mem_cons.mp h
  exact Nat.add_le_add head (ih tail)
theorem add (xs : List A) (f g : A→ Nat) :
  sum xs (fun x ↦ f x + g x)=sum xs f + sum xs g:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih =>
  simp only [sum,List.map_cons,List.sum_cons] at *
  rw [ih]; ac_rfl
theorem times (xs : List A) (k : Nat) (f : A→ Nat) :
  k * sum xs f=sum xs (fun x ↦ k * f x):=by
 induction xs with
 | nil=>simp [sum]
 | cons a xs ih =>
  simp only [sum,List.map_cons,List.sum_cons] at *
  rw [Nat.mul_add,ih]
theorem timesR (xs : List A) (k : Nat) (f : A→ Nat) :
  sum xs f * k=sum xs (fun x ↦ f x * k):=by
 rw [Nat.mul_comm,times]
 exact congrArg (sum xs) (funext fun _ ↦ Nat.mul_comm ..)
theorem exch (xs : List A) (ys : List B) (f : A→ B→ Nat) :
  sum xs (fun x ↦ sum ys (f x))=sum ys (fun y ↦ sum xs (fun x ↦ f x y)):=by
 induction xs with
 | nil=>exact (zero ys).symm
 | cons x xs ih =>
  change sum ys (f x) + sum xs (fun x ↦ sum ys (f x)) =
   sum ys (fun y ↦ f x y + sum xs (fun x ↦ f x y))
  rw [add,ih]
theorem ind (xs : List A) (p : A→ Prop) :
  sum xs (fun x ↦ if p x then 1 else 0)=mass xs p:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  simp only [mass,List.countP_cons,sum,List.map_cons,List.sum_cons] at *
  rw [ih,Nat.add_comm]
  by_cases h : p x <;> simp [h]
theorem any (xs : List A) (ys : List B) (p : B→ A→ Prop) :
  mass xs (fun x ↦ ∃ y ∈ ys,p y x) ≤ sum ys (fun y ↦ mass xs (p y)):=by
 induction ys with
 | nil=>simp [mass,sum]
 | cons y ys ih =>
  have eq : mass xs (fun x ↦ ∃ i ∈ y::ys,p i x) =
    mass xs (fun x ↦ p y x ∨ ∃ i ∈ ys,p i x):=by
   apply mass_congr
   intro x
   simp
  rw [eq]
  exact Nat.le_trans (union _ _) (Nat.add_le_add_left ih _)
theorem total_by (xs : List A) (tag : A→ B) (f : A→ Nat)
   (bs : List B) (nd : bs.Nodup) (all : ∀ x ∈ xs,tag x ∈ bs) :
   sum xs f=sum bs (fun j ↦ sum xs (fun x ↦ if tag x=j then f x else 0)):=by
 rw [exch]
 unfold sum
 apply congrArg List.sum
 apply List.map_congr_left
 intro x hx
 have h (ys : List B) (n : ys.Nodup) :
     sum ys (fun j ↦ if tag x=j then f x else 0)=if tag x ∈ ys then f x else 0:=by
   induction ys with
   | nil=>simp [sum]
   | cons j ys ih =>
     obtain ⟨no,rest⟩:=List.nodup_cons.mp n
     change (if tag x=j then f x else 0) + sum ys _=_
     rw [ih rest]
     by_cases eq : tag x=j
     · simp [eq,no]
     · simp [eq]
 exact ((h bs nd).trans (if_pos (all x hx))).symm
theorem accumulate (xs : List A) (tag : A→ B) (p : A→ Prop) (f : B→ Nat) (d : Nat)
  (each : ∀ j,d * mass xs (fun x ↦ tag x=j∧p x) ≤ f j * mass xs (fun x ↦ tag x=j)) :
  d * mass xs p ≤ sum xs (fun x ↦ f (tag x)):=by
 obtain ⟨bs,nd,h⟩:=names (xs.map tag)
 have all (x : A) (hx : x ∈ xs) : tag x ∈ bs:=h _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
 rw [← ind xs p,total_by xs tag _ bs nd all,total_by xs tag (fun x ↦ f (tag x)) bs nd all,times]
 apply le
 intro j _
 let r:=fun x ↦ tag x=j∧p x
 have a : (fun x ↦ if tag x=j then (if p x then 1 else 0) else 0) =
   (fun x ↦ if r x then 1 else 0):=by
  funext x
  by_cases e : tag x=j <;> simp [r,e]
 have b : (fun x ↦ if tag x=j then f (tag x) else 0) =
   (fun x ↦ f j * (if tag x=j then 1 else 0)):=by
  funext x
  by_cases e : tag x=j <;> simp [e]
 rw [a,b,← times,ind]
 apply Nat.le_trans _ (each j)
 apply Nat.mul_le_mul_left
 rw [← ind]
 apply le
 intro x _
 by_cases e : tag x=j∧p x <;> simp [r,e]
end A156.Sums
end
end
section
namespace A156.Detach
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace
variable {A M : Type} {ok : Query→ Prop}
theorem read_series (f : Nat→ Job A) (n i : Nat)
  (safe : ∀ x,Reads ok (f x)) : Reads ok (series f n i):=by
 induction n generalizing i with
 | zero=>rw [series]; exact read_done _
 | succ n ih =>
  rw [series]
  exact read_link (safe i) (fun _=>read_link (ih (i+1)) (fun _=>read_done _))
theorem read_chain (mk : Nat→ Node→ Query) (n i : Nat) (x : Node)
  (safe : ∀ d a,ok (mk d a)) : Reads ok (chain mk n i x):=by
 induction n generalizing i x with
 | zero=>rw [chain]; exact read_done _
 | succ n ih =>
  rw [chain]
  exact read_ask _ _ (safe i x) (fun _=>ih (i+1) _)
theorem leaf_core (v lf : Nat) : Reads Core (topLeaf v lf):=by
 unfold topLeaf
 refine read_link (read_series _ _ _ ?_) ?_
 · intro j
   exact read_chain _ _ _ _ (fun _ _=>circuit_core ..)
 intro xs
 refine read_link (read_series _ _ _ ?_) ?_
 · intro j
   exact read_chain _ _ _ _ (fun _ _=>circuit_core ..)
 exact fun _=>read_ask _ _ (circuit_core ..) (fun _=>read_done _)
theorem top_core (k : Key) : Reads Core (topRows k):=by
 unfold topRows
 refine read_link (read_series _ _ _ ?_) (fun _=>read_done _)
 intro g
 unfold topGroup
 refine read_link (read_series _ _ _ ?_) ?_
 · intro j
   exact read_ask _ _ (group_core ..) (fun _=>read_done _)
 exact fun _=>read_series _ _ _ (fun _=>leaf_core _ _)
variable (s : Signer M)
attribute [local irreducible] topRows scan attempt search
def Matcher (s : Signer M) (k : Key) (ok : Query→ Prop) : Prop :=
 ∀ h x,x ∈ (play h (s.chooseTop (play h (topRows k)).2)).1.map Prod.fst→ ok x
theorem matcher_of {k : Key} (safe : ∀ rows,Reads ok (s.chooseTop rows)) :
    Matcher s k ok:=fun h x mem=>safe _ h x mem
theorem table_log (k : Key) (h : World) :
  (play h (table s k)).1=(play h (topRows k)).1 ++
   (play h (s.chooseTop (play h (topRows k)).2)).1:=by
 simp only [table,choose,play_link,play,List.append_nil]
theorem table_iff (k : Key) (incl : ∀ x,Core x→ ok x) :
   Reads ok (table s k) ↔ Matcher s k ok:=by
 constructor
 · intro all h x mem
   apply all h x
   rw [table_log,List.map_append,List.mem_append]
   exact .inr mem
 · intro matcher h x mem
   rw [table_log,List.map_append,List.mem_append] at mem
   exact mem.elim (fun a=>incl x (top_core k h x a)) (matcher h x)
end A156.Detach
end
section
noncomputable section
namespace A156.P2.Wire
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open A156.Flow A156.Detach A156.P2
open scoped Classical
theorem qTag_eq_detach_tag (q : Query) : qTag q=Detach.tag q:=rfl
theorem secretMsg_block (k : Key) (m : Message) : (secretMsg k m).1=0:=rfl
theorem hashMsg_block (r : Salt) (m : Message) : (hashMsg r m).1=0:=rfl
theorem rootKey_block (p : Pair) : (rootKey p).1=0:=rfl
theorem wotsKey_block (p : Position) (l : Layer) (pair : Pair) : (wotsKey p l pair).1=0:=rfl
theorem circuit_block_of_ne_two {k : Nat} (hk : k ≠ 2) (l t i j s : Nat) (ns : List Node) :
    (circuit k l t i j s ns).1=0:=by
  rw [circuit_length,if_neg hk]
private theorem hdr_lt (tag kind layer i j step mask : Nat) :
  hdr tag kind layer i j step mask < 2 ^ 64:=by
 unfold hdr
 omega
private theorem hi_pair_lt (pair : Pair) : hi [pair.1,pair.2] < 4:=by
 simp only [hi]
 have h1 : pair.1.toNat < 2 ^ 129:=pair.1.isLt
 have h2 : pair.2.toNat < 2 ^ 129:=pair.2.isLt
 omega
theorem leafAt_lt (p : Position) (l : Layer) : leafAt p l < 992:=by
 rcases l with ⟨l,hl⟩
 have h0:=p.f0.isLt; have h1:=p.f1.isLt; have h2:=p.f2.isLt; have h3:=p.f3.isLt
 match l with
 | 0=>change p.f0.val < 992; omega
 | 1=>change p.f1.val < 992; omega
 | 2=>change p.f2.val < 992; omega
 | 3=>change p.f3.val < 992; omega
 | _ + 4=>omega
theorem treeAt_lt (p : Position) (l : Layer) : treeAt p l < 2 ^ 30:=by
 rcases l with ⟨l,hl⟩
 have h1:=p.f1.isLt; have h2:=p.f2.isLt; have h3:=p.f3.isLt
 match l with
 | 0=>change p.f1.val + 1024 * p.f2.val + 524288 * p.f3.val < 2 ^ 30; omega
 | 1=>change p.f2.val + 512 * p.f3.val < 2 ^ 30; omega
 | 2=>change p.f3.val < 2 ^ 30; omega
 | 3=>change 0 < 2 ^ 30; omega
 | _ + 4=>omega
theorem positionWord_lt (p : Position) : positionWord p < 2 ^ 40:=by
 unfold positionWord
 have h0:=p.f0.isLt; have h1:=p.f1.isLt; have h2:=p.f2.isLt; have h3:=p.f3.isLt
 omega
private theorem mod_div_of_mod_pow {x a b c : Nat} (h : a * b ∣ c) :
    (x % c / a) % b=(x / a) % b:=by
  rcases h with ⟨k,rfl⟩
  have h1 : x=(a * b * k) * (x / (a * b * k)) + x % (a * b * k):=(Nat.div_add_mod x _).symm
  by_cases ha : a=0
  · subst ha; simp
  have hpos : 0 < a:=Nat.pos_of_ne_zero ha
  have hd : x / a=(b * k) * (x / (a * b * k)) + (x % (a * b * k)) / a:=by
    conv=>lhs; rw [h1]
    have heq : (a * b * k) * (x / (a * b * k))=a * ((b * k) * (x / (a * b * k))):=by
      simp [Nat.mul_assoc]
    rw [heq,Nat.mul_add_div hpos]
  rw [hd]
  have hmul : (b * k) * (x / (a * b * k))=b * (k * (x / (a * b * k))):=by
    simp [Nat.mul_assoc]
  rw [hmul,Nat.mul_add_mod]
private theorem pow2_dvd_pow2 {m n : Nat} (h : m ≤ n) : 2 ^ m ∣ 2 ^ n :=
  ⟨2 ^ (n - m), by rw [← Nat.pow_add, Nat.add_sub_cancel' h]⟩
private theorem bitVec_ofNat_mod_pow2 {w m x : Nat} (h : m ≤ w) :
    (BitVec.ofNat w x).toNat % 2 ^ m=x % 2 ^ m:=by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd x (pow2_dvd_pow2 h)
private theorem circuit_toNat_mod128 (k l t i j s : Nat) (ns : List Node) :
   (circuit k l t i j s ns).2.toNat % 2 ^ 128 =
     hdr 0 k l i j s (hi ns) + t % 2 ^ 64 * 2 ^ 64:=by
 have hhdr : hdr 0 k l i j s (hi ns) < 2 ^ 64:=hdr_lt ..
 have ht : t % 2 ^ 64 < 2 ^ 64:=Nat.mod_lt _ (by decide)
 dsimp only [circuit]
 by_cases hk : k=2
 · rw [if_pos hk]
   change (BitVec.ofNat 1024 _).toNat % 2 ^ 128=_
   rw [bitVec_ofNat_mod_pow2 (by decide),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
 · rw [if_neg hk]
   change (BitVec.ofNat 512 _).toNat % 2 ^ 128=_
   rw [bitVec_ofNat_mod_pow2 (by decide),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
theorem circuit_qTag (k l t i j s : Nat) (ns : List Node) :
  qTag (circuit k l t i j s ns)=0:=circuit_tag k l t i j s ns
theorem circuit_qKind (k l t i j s : Nat) (ns : List Node) :
  qKind (circuit k l t i j s ns)=k % 16:=by
 unfold qKind
 rw [← mod_div_of_mod_pow (c:=2 ^ 128) ⟨2 ^ 116,by decide⟩,circuit_toNat_mod128]
 unfold hdr
 omega
theorem circuit_qLayer (k l t i j s : Nat) (ns : List Node) :
  qLayer (circuit k l t i j s ns)=l % 16:=by
 unfold qLayer
 rw [← mod_div_of_mod_pow (c:=2 ^ 128) ⟨2 ^ 112,by decide⟩,circuit_toNat_mod128]
 unfold hdr
 omega
theorem circuit_qTree (k l t i j s : Nat) (ns : List Node) :
  qTree (circuit k l t i j s ns)=t % 2 ^ 64:=by
 unfold qTree
 rw [← mod_div_of_mod_pow (c:=2 ^ 128) ⟨1,by decide⟩,circuit_toNat_mod128]
 have hhdr : hdr 0 k l i j s (hi ns) < 2 ^ 64:=hdr_lt ..
 have ht : t % 2 ^ 64 < 2 ^ 64:=Nat.mod_lt _ (by decide)
 omega
private theorem wotsKey_toNat_mod128 (p : Position) (l : Layer) (pair : Pair) :
  (wotsKey p l pair).2.toNat % 2 ^ 128 =
   4 + l.val * 2 ^ 8 + leafAt p l * 2 ^ 12 + hi [pair.1,pair.2] * 2 ^ 48 +
    treeAt p l * 2 ^ 64:=by
 have hl : l.val < 4:=l.isLt
 have hlf : leafAt p l < 992:=leafAt_lt p l
 have hhi : hi [pair.1,pair.2] < 4:=hi_pair_lt pair
 have htr : treeAt p l < 2 ^ 30:=treeAt_lt p l
 change (BitVec.ofNat 512 _).toNat % 2 ^ 128=_
 rw [bitVec_ofNat_mod_pow2 (by decide),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
theorem wotsKey_qTag (p : Position) (l : Layer) (pair : Pair) :
  qTag (wotsKey p l pair)=4:=wots_tag p l pair
theorem wotsKey_qKind (p : Position) (l : Layer) (pair : Pair) :
  qKind (wotsKey p l pair)=l.val:=by
 unfold qKind
 rw [← mod_div_of_mod_pow (c:=2 ^ 128) ⟨2 ^ 116,by decide⟩,wotsKey_toNat_mod128]
 have hl : l.val < 4:=l.isLt
 have hlf : leafAt p l < 992:=leafAt_lt p l
 have hhi : hi [pair.1,pair.2] < 4:=hi_pair_lt pair
 have htr : treeAt p l < 2 ^ 30:=treeAt_lt p l
 omega
theorem wotsKey_qWotsLeaf (p : Position) (l : Layer) (pair : Pair) :
  qWotsLeaf (wotsKey p l pair)=leafAt p l:=by
 unfold qWotsLeaf
 rw [← mod_div_of_mod_pow (c:=2 ^ 128) ⟨2 ^ 104,by decide⟩,wotsKey_toNat_mod128]
 have hl : l.val < 4:=l.isLt
 have hlf : leafAt p l < 992:=leafAt_lt p l
 have hhi : hi [pair.1,pair.2] < 4:=hi_pair_lt pair
 have htr : treeAt p l < 2 ^ 30:=treeAt_lt p l
 omega
theorem wotsKey_qTree (p : Position) (l : Layer) (pair : Pair) :
  qTree (wotsKey p l pair)=treeAt p l:=by
 unfold qTree
 rw [← mod_div_of_mod_pow (c:=2 ^ 128) ⟨1,by decide⟩,wotsKey_toNat_mod128]
 have hl : l.val < 4:=l.isLt
 have hlf : leafAt p l < 992:=leafAt_lt p l
 have hhi : hi [pair.1,pair.2] < 4:=hi_pair_lt pair
 have htr : treeAt p l < 2 ^ 30:=treeAt_lt p l
 omega
def flowQueryLayout (sk : Secret) (msg : Message) : QueryLayout where
 M_FTS:=FUEL_LIMIT
 saltQ:=secretMsg (prfOf sk) msg
 msgQ:=fun salt i=>hashMsg (Flow.salt (saltOf salt) i) msg
 isPlain:=fun q =>
   qTag q=1 ∨
   (qTag q=0∧(qKind q ≤ 2∨qKind q=4∨qKind q=5∨qKind q=6 ∨
     qKind q=7∨qKind q=8∨qKind q=11∨qKind q=12))
 isTopQ:=fun q=>qTag q=0∧qKind q=3∧qLayer q=3
 isFQ:=fun p q =>
   qTag q=0∧(qKind q=9∨qKind q=10)∧qTree q % 2 ^ 40=positionWord p
 isTQ:=fun l p q =>
   qTag q=0∧qKind q=3∧qLayer q=l.val∧qTree q=treeAt p ⟨l.val,by omega⟩
 isCov:=fun l p q =>
   qTag q=4∧qKind q=l.val∧qWotsLeaf q=leafAt p l∧qTree q=treeAt p l
 saltQ_block:=rfl
 msgQ_block:=fun _ _=>rfl
 msgQ_inj := fun salt s s' hs hs' eq =>
   no_repeat (saltOf salt) msg hs hs' eq
 msg_ne_salt:=fun salt s eq =>
   msg_prf (Flow.salt (saltOf salt) s) msg msg (prfOf sk) eq
 plain_ne_salt:=fun q h eq=>by
   subst eq; have:=secret_tag (prfOf sk) msg; change qTag _=2 at this
   rcases h with h | ⟨h,_⟩ <;> omega
 top_ne_salt:=fun q h eq=>by
   subst eq; have:=secret_tag (prfOf sk) msg; change qTag _=2 at this; omega
 fq_ne_salt:=fun p q h eq=>by
   subst eq; have:=secret_tag (prfOf sk) msg; change qTag _=2 at this; omega
 tq_ne_salt:=fun l p q h eq=>by
   subst eq; have:=secret_tag (prfOf sk) msg; change qTag _=2 at this; omega
 cov_ne_salt:=fun l p q h eq=>by
   subst eq; have:=secret_tag (prfOf sk) msg; change qTag _=2 at this; omega
 plain_ne_msg:=fun salt s q h eq=>by
   subst eq; have:=hash_tag (Flow.salt (saltOf salt) s) msg; change qTag _=3 at this
   rcases h with h | ⟨h,_⟩ <;> omega
 top_ne_msg:=fun salt s q h eq=>by
   subst eq; have:=hash_tag (Flow.salt (saltOf salt) s) msg; change qTag _=3 at this; omega
 fq_ne_msg:=fun salt s p q h eq=>by
   subst eq; have:=hash_tag (Flow.salt (saltOf salt) s) msg; change qTag _=3 at this; omega
 tq_ne_msg:=fun salt s l p q h eq=>by
   subst eq; have:=hash_tag (Flow.salt (saltOf salt) s) msg; change qTag _=3 at this; omega
 cov_ne_msg:=fun salt s l p q h eq=>by
   subst eq; have:=hash_tag (Flow.salt (saltOf salt) s) msg; change qTag _=3 at this; omega
 plain_not_top:=fun q h1 h2=>by
   rcases h1 with h1 | ⟨h1,hk⟩
   · omega
   · rcases hk with hk | hk | hk | hk | hk | hk | hk <;> omega
 plain_not_fq:=fun p q h1 h2=>by
   rcases h1 with h1 | ⟨h1,hk⟩
   · omega
   · rcases h2.2.1 with h9 | h10 <;>
     · rcases hk with hk | hk | hk | hk | hk | hk | hk <;> omega
 plain_not_tq:=fun l p q h1 h2=>by
   rcases h1 with h1 | ⟨h1,hk⟩
   · omega
   · rcases hk with hk | hk | hk | hk | hk | hk | hk <;> omega
 plain_not_cov:=fun l p q h1 h2=>by
   rcases h1 with h1 | ⟨h1,_⟩ <;> omega
 top_not_fq:=fun p q h1 h2=>by
   rcases h2.2.1 with h9 | h10 <;> omega
 top_not_tq:=fun l p q h1 h2=>by
   have:=l.isLt; omega
 top_not_cov:=fun l p q h1 h2=>by omega
 fq_not_tq := fun l p p' q h1 h2 => by
   rcases h1.2.1 with h9 | h10 <;> omega
 fq_not_cov := fun l p p' q h1 h2 => by omega
 tq_not_cov := fun l l' p p' q h1 h2 => by omega
 cov_same_layer := fun l l' p p' q h1 h2 => Fin.ext (by omega)
 cov_same_up := fun ⟨l, hl⟩ p p' q h1 h2 => by
   have hlf : leafAt p ⟨l, hl⟩ = leafAt p' ⟨l, hl⟩ := by omega
   have htr : treeAt p ⟨l, hl⟩ = treeAt p' ⟨l, hl⟩ := by omega
   have a0:=p.f0.isLt; have a1:=p.f1.isLt; have a2:=p.f2.isLt; have a3:=p.f3.isLt
   have b0:=p'.f0.isLt; have b1:=p'.f1.isLt; have b2:=p'.f2.isLt; have b3:=p'.f3.isLt
   match l with
   | 0 =>
     change p.f1.val + 1024 * p.f2.val + 524288 * p.f3.val =
       p'.f1.val + 1024 * p'.f2.val + 524288 * p'.f3.val at htr
     exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun _=>Fin.ext (by omega)⟩
   | 1 =>
     change p.f1.val=p'.f1.val at hlf
     change p.f2.val + 512 * p.f3.val=p'.f2.val + 512 * p'.f3.val at htr
     exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun _=>Fin.ext (by omega)⟩
   | 2 =>
     change p.f2.val=p'.f2.val at hlf
     change p.f3.val=p'.f3.val at htr
     exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun h=>by dsimp only at h; omega⟩
   | 3 =>
     change p.f3.val=p'.f3.val at hlf
     exact ⟨Fin.ext (by omega),fun h=>by dsimp only at h; omega,fun h=>by dsimp only at h; omega⟩
   | _ + 4=>omega
 tq_same_layer := fun l l' p p' q h1 h2 => Fin.ext (by omega)
 tq_same_tree := fun ⟨l, hl⟩ p p' q h1 h2 => by
   have a1:=p.f1.isLt; have a2:=p.f2.isLt; have a3:=p.f3.isLt
   have b1:=p'.f1.isLt; have b2:=p'.f2.isLt; have b3:=p'.f3.isLt
   match l with
   | 0 =>
     have htr : treeAt p ⟨0, by decide⟩ = treeAt p' ⟨0, by decide⟩ := h1.2.2.2.symm.trans h2.2.2.2
     change p.f1.val + 1024 * p.f2.val + 524288 * p.f3.val =
       p'.f1.val + 1024 * p'.f2.val + 524288 * p'.f3.val at htr
     exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun _=>Fin.ext (by omega)⟩
   | 1 =>
     have htr : treeAt p ⟨1, by decide⟩ = treeAt p' ⟨1, by decide⟩ := h1.2.2.2.symm.trans h2.2.2.2
     change p.f2.val + 512 * p.f3.val=p'.f2.val + 512 * p'.f3.val at htr
     exact ⟨Fin.ext (by omega),fun _=>Fin.ext (by omega),fun h=>by dsimp only at h; omega⟩
   | 2 =>
     have htr : treeAt p ⟨2, by decide⟩ = treeAt p' ⟨2, by decide⟩ := h1.2.2.2.symm.trans h2.2.2.2
     change p.f3.val=p'.f3.val at htr
     exact ⟨Fin.ext (by omega),fun h=>by dsimp only at h; omega,fun h=>by dsimp only at h; omega⟩
   | _ + 3=>omega
 fq_same_pos := fun p p' q h1 h2 => by
   have hw : positionWord p = positionWord p' := h1.2.2.symm.trans h2.2.2
   unfold positionWord at hw
   have a0:=p.f0.isLt; have a1:=p.f1.isLt; have a2:=p.f2.isLt; have a3:=p.f3.isLt
   have b0:=p'.f0.isLt; have b1:=p'.f1.isLt; have b2:=p'.f2.isLt; have b3:=p'.f3.isLt
   exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩
theorem wotsKey_isCov (sk : Secret) (msg : Message) (p : Position) (l : Layer) (pair : Pair) :
  (flowQueryLayout sk msg).isCov l p (wotsKey p l pair) :=
 ⟨wotsKey_qTag p l pair,wotsKey_qKind p l pair,wotsKey_qWotsLeaf p l pair,wotsKey_qTree p l pair⟩
theorem groupKey_isPlain (sk : Secret) (msg : Message) (s : Key) (l t g j : Nat) :
  (flowQueryLayout sk msg).isPlain (groupKey s l t g j) :=
 .inl (group_tag s l t g j)
theorem tag_one_isPlain (sk : Secret) (msg : Message) {q : Query} (h : Detach.tag q=1) :
    (flowQueryLayout sk msg).isPlain q := .inl h
theorem circuit_plain_kind (sk : Secret) (msg : Message) {k : Nat}
    (hk : k ≤ 2∨k=4∨k=5∨k=6∨k=7∨k=8∨k=11∨k=12)
    (l t i j s : Nat) (ns : List Node) :
    (flowQueryLayout sk msg).isPlain (circuit k l t i j s ns):=by
  refine .inr ⟨circuit_qTag k l t i j s ns,?_⟩
  rw [circuit_qKind]
  have hmod : k % 16=k:=Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  exact hk
theorem circuit_top_isTopQ (sk : Secret) (msg : Message) (t i j s : Nat) (ns : List Node) :
  (flowQueryLayout sk msg).isTopQ (circuit 3 3 t i j s ns) :=
 ⟨circuit_qTag ..,by rw [circuit_qKind],by rw [circuit_qLayer]⟩
theorem circuit_tree_isTQ (sk : Secret) (msg : Message) (l : Fin 3) (p : Position)
   (i j s : Nat) (ns : List Node) :
   (flowQueryLayout sk msg).isTQ l p (circuit 3 l.val (treeAt p ⟨l.val,by omega⟩) i j s ns):=by
 have hl : l.val < 3:=l.isLt
 have htr : treeAt p ⟨l.val,by omega⟩ < 2 ^ 64:=Nat.lt_trans (treeAt_lt p _) (by decide)
 exact ⟨circuit_qTag .., by rw [circuit_qKind], by rw [circuit_qLayer, Nat.mod_eq_of_lt (by omega)],
   by rw [circuit_qTree,Nat.mod_eq_of_lt htr]⟩
theorem circuit_owner_isFQ (sk : Secret) (msg : Message) {k : Nat} (hk : k=9∨k=10)
    (p : Position) (l t i j s : Nat) (ns : List Node)
    (ht : t % 2 ^ 40=positionWord p) :
    (flowQueryLayout sk msg).isFQ p (circuit k l t i j s ns):=by
  refine ⟨circuit_qTag ..,?_,?_⟩
  · rw [circuit_qKind]
    rcases hk with rfl | rfl <;> simp
  · rw [circuit_qTree]
    have hdiv : 2 ^ 40 ∣ 2 ^ 64:=⟨2 ^ 24,by decide⟩
    rw [Nat.mod_mod_of_dvd t hdiv,ht]
theorem balanced_fiber_of_reads {A : Type} {P : Query→ Prop} {p : Job A}
    (hp : Reads P p) {q : Query} (hq : ¬ P q) {xs : List World} (hb : Balanced xs q)
    (s : Seen A) :
    Balanced (fiber p s xs) q:=by
  refine balanced_filterP_of_swap hb _ fun g u v => ?_
  have hfree : Fresh p g q:=fun hm=>hq (hp g q hm)
  have hpres : play (swap q u v g) p=play g p:=put_preserves p _ rfl hfree
  rw [hpres]
theorem subBal_fiber_reads {L : QueryLayout} {A : Type} {plan : Job A}
    {xs0 xs : List World} {p : Position} {c t : Nat}
    (hreads : Reads (Mine L p c t) plan) (hs : SubBal L xs0 p c t xs) (s : Seen A) :
    SubBal L xs0 p c t (fiber plan s xs) :=
  fun q hb hnot=>balanced_fiber_of_reads hreads hnot (hs q hb hnot) s
theorem topLeaf_reads_plain (sk : Secret) (msg : Message) (v lf : Nat) :
  Reads (flowQueryLayout sk msg).isPlain (topLeaf v lf):=by
 unfold topLeaf
 refine read_link (read_series _ _ _ fun j=>read_chain _ _ _ _ fun _ _ =>
  circuit_plain_kind sk msg (.inl (by decide)) ..) fun _ =>
  read_link (read_series _ _ _ fun j=>read_chain _ _ _ _ fun _ _ =>
   circuit_plain_kind sk msg (.inl (by decide)) ..) fun _ =>
   read_ask _ _ (circuit_plain_kind sk msg (.inl (by decide)) ..) fun _=>read_done _
theorem topRows_reads_plain (sk : Secret) (msg : Message) (k : Key) :
  Reads (flowQueryLayout sk msg).isPlain (topRows k):=by
 unfold topRows
 refine read_link (read_series _ _ _ fun g => ?_) fun _=>read_done _
 unfold topGroup
 refine read_link (read_series _ _ _ fun j =>
  read_ask _ _ (groupKey_isPlain sk msg ..) fun _=>read_done _) fun _ =>
  read_series _ _ _ fun j=>topLeaf_reads_plain sk msg (joinRaw _) (4 * g + j)
end A156.P2.Wire
end
end
section
noncomputable section
namespace A156.P2.Hard
open A156.Flow A156.Trace A156.Window A156.Sampling A156.Frequency A156.Detach A156.Paid
open A156.P2 A156.P2.Wire
open scoped Classical
def OneBlockBalanced (xs : List World) : Prop :=
 ∀ q : Query,q.1=0→ Balanced xs q
theorem oneBlockBalanced_iff (xs : List World) :
   OneBlockBalanced xs ↔ ∀ v : BitVec 512,Balanced xs (⟨0,v⟩ : Query):=by
 constructor
 · intro h v; exact h ⟨0,v⟩ rfl
 · intro h q hq
   rcases q with ⟨n,v⟩
   dsimp only at hq
   subst hq
   exact h v
def flowQueryLayout1 (sk : Secret) (msg : Message) : QueryLayout where
 M_FTS:=FUEL_LIMIT
 saltQ:=secretMsg (prfOf sk) msg
 msgQ:=fun salt i=>hashMsg (Flow.salt (saltOf salt) i) msg
 isPlain:=(flowQueryLayout sk msg).isPlain
 isTopQ:=fun q=>q.1=0∧(flowQueryLayout sk msg).isTopQ q
 isFQ:=fun p q=>q.1=0∧(flowQueryLayout sk msg).isFQ p q
 isTQ:=fun l p q=>q.1=0∧(flowQueryLayout sk msg).isTQ l p q
 isCov:=fun l p q=>q.1=0∧(flowQueryLayout sk msg).isCov l p q
 saltQ_block:=(flowQueryLayout sk msg).saltQ_block
 msgQ_block:=(flowQueryLayout sk msg).msgQ_block
 msgQ_inj:=(flowQueryLayout sk msg).msgQ_inj
 msg_ne_salt:=(flowQueryLayout sk msg).msg_ne_salt
 plain_ne_salt:=(flowQueryLayout sk msg).plain_ne_salt
 top_ne_salt:=fun q h=>(flowQueryLayout sk msg).top_ne_salt q h.2
 fq_ne_salt:=fun p q h=>(flowQueryLayout sk msg).fq_ne_salt p q h.2
 tq_ne_salt:=fun l p q h=>(flowQueryLayout sk msg).tq_ne_salt l p q h.2
 cov_ne_salt:=fun l p q h=>(flowQueryLayout sk msg).cov_ne_salt l p q h.2
 plain_ne_msg:=(flowQueryLayout sk msg).plain_ne_msg
 top_ne_msg:=fun salt s q h=>(flowQueryLayout sk msg).top_ne_msg salt s q h.2
 fq_ne_msg:=fun salt s p q h=>(flowQueryLayout sk msg).fq_ne_msg salt s p q h.2
 tq_ne_msg:=fun salt s l p q h=>(flowQueryLayout sk msg).tq_ne_msg salt s l p q h.2
 cov_ne_msg:=fun salt s l p q h=>(flowQueryLayout sk msg).cov_ne_msg salt s l p q h.2
 plain_not_top:=fun q h1 h2=>(flowQueryLayout sk msg).plain_not_top q h1 h2.2
 plain_not_fq:=fun p q h1 h2=>(flowQueryLayout sk msg).plain_not_fq p q h1 h2.2
 plain_not_tq:=fun l p q h1 h2=>(flowQueryLayout sk msg).plain_not_tq l p q h1 h2.2
 plain_not_cov:=fun l p q h1 h2=>(flowQueryLayout sk msg).plain_not_cov l p q h1 h2.2
 top_not_fq:=fun p q h1 h2=>(flowQueryLayout sk msg).top_not_fq p q h1.2 h2.2
 top_not_tq:=fun l p q h1 h2=>(flowQueryLayout sk msg).top_not_tq l p q h1.2 h2.2
 top_not_cov:=fun l p q h1 h2=>(flowQueryLayout sk msg).top_not_cov l p q h1.2 h2.2
 fq_not_tq := fun p l p' q h1 h2 => (flowQueryLayout sk msg).fq_not_tq p l p' q h1.2 h2.2
 fq_not_cov := fun p l p' q h1 h2 => (flowQueryLayout sk msg).fq_not_cov p l p' q h1.2 h2.2
 tq_not_cov := fun l p l' p' q h1 h2 => (flowQueryLayout sk msg).tq_not_cov l p l' p' q h1.2 h2.2
 cov_same_layer := fun l l' p p' q h1 h2 => (flowQueryLayout sk msg).cov_same_layer l l' p p' q h1.2 h2.2
 cov_same_up := fun l p p' q h1 h2 => (flowQueryLayout sk msg).cov_same_up l p p' q h1.2 h2.2
 tq_same_layer := fun l l' p p' q h1 h2 => (flowQueryLayout sk msg).tq_same_layer l l' p p' q h1.2 h2.2
 tq_same_tree := fun l p p' q h1 h2 => (flowQueryLayout sk msg).tq_same_tree l p p' q h1.2 h2.2
 fq_same_pos := fun p p' q h1 h2 => (flowQueryLayout sk msg).fq_same_pos p p' q h1.2 h2.2
theorem wotsKey_isCov1 (sk : Secret) (msg : Message) (p : Position) (l : Layer) (pair : Pair) :
  (flowQueryLayout1 sk msg).isCov l p (wotsKey p l pair) :=
 ⟨wotsKey_block p l pair,wotsKey_isCov sk msg p l pair⟩
theorem circuit_top_isTopQ1 (sk : Secret) (msg : Message) (t i j s : Nat) (ns : List Node) :
  (flowQueryLayout1 sk msg).isTopQ (circuit 3 3 t i j s ns) :=
 ⟨circuit_block_of_ne_two (by decide) ..,circuit_top_isTopQ sk msg t i j s ns⟩
theorem circuit_tree_isTQ1 (sk : Secret) (msg : Message) (l : Fin 3) (p : Position)
  (i j s : Nat) (ns : List Node) :
  (flowQueryLayout1 sk msg).isTQ l p (circuit 3 l.val (treeAt p ⟨l.val,by omega⟩) i j s ns) :=
 ⟨circuit_block_of_ne_two (by decide) ..,circuit_tree_isTQ sk msg l p i j s ns⟩
theorem circuit_owner_isFQ1 (sk : Secret) (msg : Message) {k : Nat} (hk : k=9∨k=10)
    (p : Position) (l t i j s : Nat) (ns : List Node)
    (ht : t % 2 ^ 40=positionWord p) :
    (flowQueryLayout1 sk msg).isFQ p (circuit k l t i j s ns) :=
  ⟨circuit_block_of_ne_two (by rcases hk with rfl | rfl <;> decide) ..,
    circuit_owner_isFQ sk msg hk p l t i j s ns ht⟩
theorem topRows_reads_plain1 (sk : Secret) (msg : Message) (k : Key) :
  Reads (flowQueryLayout1 sk msg).isPlain (topRows k) :=
 topRows_reads_plain sk msg k
end A156.P2.Hard
end
end
section
namespace A156.Detach
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace
open A156.Codec (CodecValue)
variable {A M : Type} {s : Signer M} {k : Key}
def Fixed (p : Job A) := ∀ g h,Same g h→ (play g p).2=(play h p).2
def FixedStatus (p : Job (Nat ⊕ CodecValue)) :=
 ∀ g h,Same g h→ outcome (play g p).2=outcome (play h p).2
theorem fixed_of_reads {p : Job A} (r : Reads Away p) : Fixed p :=
  fun _ _ off=>drop_result r off
theorem fixed_done (v : A) : Fixed (.done v):=fun _ _ _=>rfl
theorem fixed_search (next : M→ Job (Option (M × Pair))) (p : Position)
   (l : Layer) (nd : Node) (n j : Nat) (x : M) (safe : ∀ v,Fixed (next v)) :
   Fixed (search next p l nd n j x):=by
 intro g h off
 induction n generalizing x j with
 | zero=>rw [search]; rfl
 | succ n ih =>
   rw [search,link_result,link_result,safe x g h off]
   cases (play h (next x)).2 with
   | none=>rfl
   | some v =>
     rcases v with ⟨u,q⟩
     simp only [ask_result,off _ (wots_away p l q)]
     split
     · rfl
     split
     · rfl
     exact ih _ _
structure Control (s : Signer M) (k : Key) : Prop where
 pre : ∀ t d l,l ≠ 3→ ∀ x,Fixed (s.prepare k t d l x)
 step : ∀ t d l x nd,Fixed (s.next k t d l x nd)
theorem control_of_reads
   (pre : ∀ t d l,l ≠ 3→ ∀ x,Reads Away (s.prepare k t d l x))
   (step : ∀ t d l x nd,Reads Away (s.next k t d l x nd)) :
   Control s k :=
 ⟨fun t d l ne x=>fixed_of_reads (pre t d l ne x),
  fun t d l x nd=>fixed_of_reads (step t d l x nd)⟩
theorem bind_status {p : Job A} {f : A→ Job (Nat ⊕ CodecValue)}
    (hp : Fixed p) (hf : ∀ x,FixedStatus (f x)) : FixedStatus (link p f):=by
  intro g h off
  rw [link_result,link_result,hp g h off]
  exact hf _ g h off
attribute [local irreducible] search
theorem fixed_stage (safe : Control s k) (t : Top) (d : Draw) (l : Layer)
   (x : M) (f : M→ Job (Nat ⊕ CodecValue)) (rest : ∀ y,FixedStatus (f y)) :
   FixedStatus (stage s k t d l x f):=by
 have pre : Fixed (if l=3 then .done (x,t.first d.pos.f3) else s.prepare k t d l x):=by
   split
   · exact fixed_done _
   · exact safe.pre _ _ _ (by assumption) _
 unfold stage
 apply bind_status pre
 intro a
 apply bind_status (fixed_search _ _ _ _ _ _ _ (fun y=>safe.step t d l y a.2))
 intro sel g h off
 cases sel with
 | none=>rfl
 | some v =>
   rcases v with ⟨u,q⟩
   simp only [ask_result,off _ (wots_away d.pos l q)]
   exact rest _ g h off
theorem fixed_attempt (safe : Control s k) (rows : List Node) (t : Top)
  (r : Salt) (d : Draw) : FixedStatus (attempt s k rows t r d):=by
 unfold attempt
 refine fixed_stage safe _ _ _ _ _ fun _ =>
  fixed_stage safe _ _ _ _ _ fun _ =>
  fixed_stage safe _ _ _ _ _ fun _ =>
  fixed_stage safe _ _ _ _ _ ?_
 intro x g h _
 rw [link_result,link_result]
 rfl
theorem transport (safe : Control s k) {g h : World} (off : Same g h)
    {b : Gates} {rows : List Node} {t : Top} (ok : Agrees h b (attempt s k rows t)) :
    Agrees g b (attempt s k rows t):=by
  intro r d
  exact (fixed_attempt safe rows t r d g h off).trans (ok r d)
end A156.Detach
end
section
namespace A156.Detach
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace
variable {M : Type} {s : Signer M} {k : Key} {sk : Secret}
def starts (sk : Secret) (h : World) (m : Message):=saltOf (h (secretMsg (prfOf sk) m))
theorem starts_separate (sk : Secret) : Separate (starts sk):=by
 intro g h off
 funext m
 exact congrArg saltOf (off _ (secret_away _ _))
abbrev Verdict:=Salt→ Draw→ Option Nat
def decisions (s : Signer M) (k : Key) (h : World) : Tab→ Option Verdict
 | (_,none)=>none
 | (rows,some t)=>some (fun r d=>outcome (play h (attempt s k rows t r d)).2)
theorem stable_decisions (safe : Control s k) (t : Tab) :
   Separate (fun h=>decisions s k h t):=by
 intro g h off
 rcases t with ⟨rows,_ | top⟩
 · rfl
 exact congrArg some (funext fun r=>funext fun d =>
   fixed_attempt safe rows top r d g h off)
structure Background where
 tab : Tab
 initial : Message→ Salt
 verdict : Option Verdict
def background (s : Signer M) (sk : Secret) (h : World) : Background :=
 let t:=(play h (table s (seedOf sk))).2
 ⟨t,starts sk h,decisions s (seedOf sk) h t⟩
structure Detached (s : Signer M) (sk : Secret) : Prop where
 tab : Fixed (table s (seedOf sk))
 gate : Control s (seedOf sk)
theorem detached_of_reads (matcher : Matcher s (seedOf sk) Away)
  (pre : ∀ t d l,l ≠ 3→ ∀ x,Reads Away (s.prepare (seedOf sk) t d l x))
  (step : ∀ t d l x nd,Reads Away (s.next (seedOf sk) t d l x nd)) :
  Detached s sk :=
 ⟨fixed_of_reads ((table_iff s _ (fun _=>core_away)).mpr matcher),
  control_of_reads pre step⟩
theorem background_separate (sep : Detached s sk) : Separate (background s sk):=by
 intro g h off
 dsimp only [background]
 rw [sep.tab g h off,starts_separate sk g h off]
 exact congrArg (Background.mk _ _) (stable_decisions sep.gate _ g h off)
theorem post {A B : Type} {f : World→ A} (sep : Separate f) (project : A→ B) :
    Separate (fun h=>project (f h)):=by
  intro g h off
  exact congrArg project (sep g h off)
structure Sheet where
 target : Target
 gates : Gates
 salt0 : Message→ Salt
def Available (s : Signer M) (sk : Secret) (b : Sheet) (g : World) : Prop :=
 ∃ rows top,(play g (table s (seedOf sk))).2=(rows,some top) ∧
  top.target=b.target ∧
  (∀ m,saltOf (g (secretMsg (prfOf sk) m))=b.salt0 m) ∧
  Agrees g b.gates (attempt s (seedOf sk) rows top)
def Fits (x : Background) (b : Sheet) : Prop :=
 ∃ rows t,x.tab=(rows,some t)∧t.target=b.target∧x.initial=b.salt0 ∧
   x.verdict=some (fun _ d=>code b.gates d.pos)
attribute [local irreducible] table attempt
theorem fits_tab (s : Signer M) (sk : Secret) (h : World) (b : Sheet) (x : Tab) :
   Fits ⟨x,starts sk h,decisions s (seedOf sk) h x⟩ b ↔
   ∃ rows top,x=(rows,some top) ∧
       top.target=b.target ∧
       (∀ m,saltOf (h (secretMsg (prfOf sk) m))=b.salt0 m) ∧
       Agrees h b.gates (attempt s (seedOf sk) rows top):=by
 dsimp only [Fits]
 constructor
 · rintro ⟨rows,t,tab,tar,ss,dd⟩
   refine ⟨rows,t,tab,tar,fun m=>congrFun ss m,?_⟩
   rw [tab,decisions] at dd
   exact fun r d=>congrFun (congrFun (Option.some.inj dd) r) d
 · rintro ⟨rows,t,tab,tar,ss,agree⟩
   refine ⟨rows,t,tab,tar,funext ss,?_⟩
   rw [tab,decisions]
   exact congrArg some (funext fun r=>funext (agree r))
theorem fits_iff (h : World) (b : Sheet) :
  Fits (background s sk h) b ↔ Available s sk b h :=
 fits_tab s sk h b (play h (table s (seedOf sk))).2
end A156.Detach
end
section
noncomputable section
namespace A156.Detach
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace
open scoped Classical
variable {M : Type} {s : Signer M} {sk : Secret}
def HasSheet (x : Background) := ∃ b,Fits x b
def pick (x : Background) : Sheet :=
 if ok : HasSheet x then Classical.choose ok
 else ⟨fun _=>0,⟨fun _=>false,fun _=>false,fun _=>false,fun _=>false⟩,fun _=>0⟩
theorem pick_fits {x : Background} (ok : HasSheet x) : Fits x (pick x):=by
  rw [pick,dif_pos ok]
  exact Classical.choose_spec ok
theorem sheet_available (h : World) (ok : HasSheet (background s sk h)) :
  Available s sk (pick (background s sk h)) h :=
 (fits_iff h _).mp (pick_fits ok)
theorem usable_iff (h : World) :
  HasSheet (background s sk h) ↔ ∃ b,Available s sk b h :=
 exists_congr fun b=>fits_iff h b
theorem draw_exists (p : Position) : ∃ d : Draw,d.pos=p:=by
 have pos : 0 < owners p:=by
  unfold owners arity
  split <;> split <;> decide
 exact ⟨⟨p,⟨0,pos⟩,0,0,0,0⟩,rfl⟩
theorem sheet_unique {x : Background} {a b : Sheet} (ha : Fits x a) (hb : Fits x b) :
    a.target=b.target∧a.salt0=b.salt0 ∧
    (∀ p,code a.gates p=code b.gates p)∧keep a.gates=keep b.gates:=by
  obtain ⟨_,u,hu,ta,sa,da⟩:=ha
  obtain ⟨_,v,hv,tb,sb,db⟩:=hb
  have eq : u=v:=Option.some.inj (Prod.mk.inj (hu.symm.trans hv)).2
  subst v
  have same (p : Position) : code a.gates p=code b.gates p:=by
    obtain ⟨d,rfl⟩:=draw_exists p
    exact congrFun (congrFun (Option.some.inj (da.symm.trans db)) 0) d
  refine ⟨ta.symm.trans tb,sa.symm.trans sb,same,?_⟩
  funext p
  rw [keep,keep,same]
theorem projection (sep : Detached s sk) (condition : Background→ Prop)
  (valid : ∀ g,condition (background s sk g)→ ∃ b,Available s sk b g) :
  Separate (background s sk) ∧
  ∀ h,condition (background s sk h)→ Available s sk (pick (background s sk h)) h :=
 ⟨background_separate sep,fun h ok=>sheet_available h ((usable_iff h).mpr (valid h ok))⟩
end A156.Detach
end
end
section
noncomputable section
namespace A156.Detach
open A156.Flow A156.Sampling A156.Paid A156.Window A156.Trace
open A156.Codec (CodecValue)
open scoped Classical
variable {A M : Type} {s : Signer M} {k : Key} {sk : Secret}
structure Policy (s : Signer M) (sk : Secret) : Prop where
 matcher : Matcher s (seedOf sk) Away
 pre : ∀ t d l,l ≠ 3→ ∀ x,Reads Away (s.prepare (seedOf sk) t d l x)
 step : ∀ t d l x nd,Reads Away (s.next (seedOf sk) t d l x nd)
theorem detached (a : Policy s sk) : Detached s sk :=
 detached_of_reads a.matcher a.pre a.step
end A156.Detach
end
end
section
noncomputable section
namespace A156.Early.FlowBridge
open A156.Trace A156.Frequency A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Detach
open A156.Early.Weighted A156.Early.Falling
open scoped Classical
structure PrfPolicy {M : Type} (s : Signer M) (sk : Secret) : Prop extends Policy s sk where
  matcher_noPrf : Matcher s (seedOf sk) NoPrf
  pre_noPrf : ∀ t d l,l ≠ 3→ ∀ x,Reads NoPrf (s.prepare (seedOf sk) t d l x)
  step_noPrf : ∀ t d l x nd,Reads NoPrf (s.next (seedOf sk) t d l x nd)
  finish_noPrf : ∀ t r d x,Reads NoPrf (s.finish (seedOf sk) t r d x)
theorem wots_noPrf (p : Position) (l : Layer) (x : Pair) : NoPrf (wotsKey p l x) :=
 fun k m=>tag_ne (wots_tag p l x) (secret_tag k m) (by decide)
theorem hash_noPrf (r : Salt) (m : Message) : NoPrf (hashMsg r m) :=
 fun k m' => msg_prf r m m' k
def SameNoPrf (g h : World) : Prop := ∀ x,NoPrf x→ g x=h x
theorem exact_trace_noPrf {A : Type} {p : Job A} (allowed : Reads NoPrf p)
    {g h : World} (off : SameNoPrf g h) : play g p=play h p :=
  (play_eq_iff p h g).mpr (fun x mem=>off x (allowed h x mem))
theorem drop_result_noPrf {A : Type} {p : Job A} (allowed : Reads NoPrf p)
    {g h : World} (off : SameNoPrf g h) : (play g p).2=(play h p).2 :=
  congrArg Prod.snd (exact_trace_noPrf allowed off)
theorem read_search_noPrf {M : Type} (next : M→ Job (Option (M × Pair))) (p : Position)
    (l : Layer) (nd : Node) (n j : Nat) (x : M) (safe : ∀ v,Reads NoPrf (next v)) :
    Reads NoPrf (search next p l nd n j x):=by
  induction n generalizing x j with
  | zero=>rw [search]; exact read_done _
  | succ n ih =>
    rw [search]
    apply read_link (safe x)
    rintro (_ | ⟨y,q⟩)
    · exact read_done _
    apply read_ask _ _ (wots_noPrf p l q)
    intro z
    dsimp only
    split
    · exact read_done _
    split
    · exact read_done _
    exact ih _ _
section SignerScope
variable {M : Type} {s : Signer M} {sk : Secret}
theorem table_noPrf (a : PrfPolicy s sk) : Reads NoPrf (table s (seedOf sk)) :=
 (table_iff s (seedOf sk) (fun _=>core_noPrf)).mpr a.matcher_noPrf
theorem keygen_noPrf (a : PrfPolicy s sk) : Reads NoPrf (keygen s sk):=by
 unfold keygen
 exact read_link (table_noPrf a)
  (fun _=>read_ask _ _ (core_noPrf (root_core _)) (fun _=>read_done _))
theorem stage_noPrf (a : PrfPolicy s sk) (t : Top) (d : Draw) (l : Layer)
   (x : M) (f : M→ Job (Nat ⊕ Codec.CodecValue)) (rest : ∀ y,Reads NoPrf (f y)) :
   Reads NoPrf (stage s (seedOf sk) t d l x f):=by
 unfold stage
 refine read_link ?_ ?_
 · split
   · exact read_done _
   · exact a.pre_noPrf _ _ _ (by assumption) _
 intro pre
 apply read_link (read_search_noPrf _ _ _ _ _ _ _ (fun y=>a.step_noPrf t d l y pre.2))
 rintro (_ | ⟨u,q⟩)
 · exact read_done _
 · exact read_ask _ _ (wots_noPrf d.pos l q) (fun _=>rest _)
theorem attempt_noPrf (a : PrfPolicy s sk) (rows : List Node) (t : Top)
  (r : Salt) (d : Draw) : Reads NoPrf (attempt s (seedOf sk) rows t r d):=by
 unfold attempt
 refine stage_noPrf a _ _ _ _ _ fun _ =>
  stage_noPrf a _ _ _ _ _ fun _ =>
  stage_noPrf a _ _ _ _ _ fun _ =>
  stage_noPrf a _ _ _ _ _ fun w =>
  read_link (a.finish_noPrf t r d w) (fun _=>read_done _)
theorem scan_noPrf (a : PrfPolicy s sk) (t : Target) (msg : Message) (r : Salt)
   (rows : List Node) (top : Top) (n i j : Nat) (d : Dead) :
   Reads NoPrf (scan t msg r (attempt s (seedOf sk) rows top) n i j d):=by
 induction n generalizing i j d with
 | zero=>rw [scan]; exact read_done _
 | succ n ih =>
   rw [scan]
   apply read_ask _ _ (hash_noPrf (salt r i) msg)
   intro z
   split
   · apply read_link (attempt_noPrf a rows top (salt r i) (readDraw z))
     rintro (l | v)
     · dsimp only
       split
       · exact read_done _
       · exact ih _ _ _
     · exact read_done _
   · exact ih _ _ _
theorem secretMsg_inj_both {k₁ k₂ : Key} {m₁ m₂ : Message}
    (e : secretMsg k₁ m₁ = secretMsg k₂ m₂) : k₁ = k₂ ∧ m₁ = m₂ := by
  have h:=congrArg A156.Flow.value e
  rw [prf_bits,prf_bits] at h
  have hk₁ : k₁.toNat < 2^128:=k₁.isLt
  have hk₂ : k₂.toNat < 2^128:=k₂.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;> omega
theorem decisions_invar_noPrf (a : PrfPolicy s sk) (t : Tab)
   {g h : World} (off : SameNoPrf g h) :
   decisions s (seedOf sk) g t=decisions s (seedOf sk) h t:=by
 rcases t with ⟨rows,_ | top⟩
 · rfl
 · simp only [decisions]
   congr 1
   funext r d
   exact congrArg outcome (drop_result_noPrf (attempt_noPrf a rows top r d) off)
attribute [local irreducible] topRows table attempt scan search
theorem background_same_core_noPrf (a : PrfPolicy s sk)
   {g h : World} (off : SameNoPrf g h) :
   ∃ t v,background s sk g=⟨t,starts sk g,v⟩ ∧
          background s sk h=⟨t,starts sk h,v⟩:=by
 have htab : (play g (table s (seedOf sk))).2=(play h (table s (seedOf sk))).2 :=
   drop_result_noPrf (table_noPrf a) off
 refine ⟨(play h (table s (seedOf sk))).2,
   decisions s (seedOf sk) h (play h (table s (seedOf sk))).2,?_,rfl⟩
 dsimp only [background]
 rw [htab]
 exact congrArg (Background.mk _ _) (decisions_invar_noPrf a _ off)
theorem background_core_invar_noPrf (a : PrfPolicy s sk)
  {g h : World} (off : SameNoPrf g h) :
  (background s sk g).tab=(background s sk h).tab ∧
  (background s sk g).verdict=(background s sk h).verdict:=by
 obtain ⟨t,v,hg,hh⟩:=background_same_core_noPrf a off
 rw [hg,hh]
 exact ⟨rfl,rfl⟩
private def removeOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | []=>[]
  | a :: t=>if a=x then t else a :: removeOne x t
private theorem removeOne_length {α : Type} [DecidableEq α] (x : α) (l : List α) (hx : x ∈ l) :
    (removeOne x l).length + 1=l.length:=by
  induction l with
  | nil=>cases hx
  | cons a t ih =>
    unfold removeOne
    by_cases he : a=x
    · rw [if_pos he]; simp
    · rw [if_neg he]
      have ht : x ∈ t:=by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl he
        · exact hmem
      have hlen:=ih ht
      simp only [List.length_cons]
      omega
private theorem mem_removeOne_of_ne {α : Type} [DecidableEq α] {x y : α} {l : List α}
    (hy : y ∈ l) (hne : y ≠ x) : y ∈ removeOne x l:=by
  induction l with
  | nil=>cases hy
  | cons a t ih =>
    unfold removeOne
    rcases List.mem_cons.mp hy with rfl | hmem
    · rw [if_neg hne]
      exact List.mem_cons_self
    · by_cases he : a=x
      · rw [if_pos he]; exact hmem
      · rw [if_neg he]; exact List.mem_cons_of_mem a (ih hmem)
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    (l₁ l₂ : List α) (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁,x ∈ l₂) :
    l₁.length ≤ l₂.length:=by
  induction l₁ generalizing l₂ with
  | nil=>exact Nat.zero_le _
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hnot,hndt⟩:=hnd
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hsub' : ∀ x ∈ t, x ∈ removeOne a l₂ := by
      intro x hx
      have hne : x ≠ a:=fun he=>hnot (he ▸ hx)
      exact mem_removeOne_of_ne (hsub x (List.mem_cons_of_mem a hx)) hne
    have hih:=ih (removeOne a l₂) hndt hsub'
    have hlen:=removeOne_length a l₂ ha
    simp only [List.length_cons]
    omega
end SignerScope
end A156.Early.FlowBridge
end
end
section
namespace A156.Usable
open A156.Flow A156.Poly
def nUsable : Layer→ Nat | 0=>0xc401414490310b267633f2d86d0f | 1=>0xb90aa18dfae16f40d7e90277abe4 | 2=>0xc8ddbbed8b5e85b79dc51fbef93e | _=>0xa01a87f459565043b71ff2c095d4
def threshold (l : Layer):=(lengthAt l - 7 + 1)/2
def pairs : Nat→ Nat | 0=>0 | n+1=>pairs n + n
def limited (a d : Nat) : Nat→ Nat→ Nat
 | 0,_=>1
 | n+1,0=>a * limited a d n 0
 | n+1,k+1=>a * limited a d n (k+1) + d * limited a d n k
def closed (a d n : Nat):=a^n + n*d*a^(n-1) + pairs n*d*d*a^(n-2)
theorem zero_starts (a d n : Nat) : limited a d n 0=a^n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [limited,ih,Nat.pow_succ']
theorem one_start (a d n : Nat) : limited a d (n+1) 1=a^(n+1)+(n+1)*d*a^n:=by
 induction n with
 | zero=>simp [limited]
 | succ n ih =>
  rw [limited,ih,zero_starts,Nat.pow_succ a (n+1),Nat.pow_succ a n]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul]
  ac_rfl
theorem two_starts (a d n : Nat) : limited a d n 2=closed a d n:=by
 induction n with
 | zero=>simp [limited,closed,pairs]
 | succ n ih =>
   cases n with
   | zero=>simp [limited,closed,pairs]
   | succ n =>
     rw [limited,ih,one_start,closed,closed,show pairs (n+1+1)=pairs (n+1)+(n+1) by rfl]
     cases n with
     | zero=>simp [pairs]; simp only [Nat.pow_two,Nat.two_mul,Nat.mul_add,Nat.add_mul]; ac_rfl
     | succ n =>
       rw [show n+1+1+1-1=n+1+1 by omega,show n+1+1+1-2=n+1 by omega,
         show n+1+1-1=n+1 by omega,show n+1+1-2=n by omega,
         Nat.pow_succ a (n+1+1),Nat.pow_succ a (n+1),Nat.pow_succ a n]
       simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]
       ac_rfl
def weight (w n k : Nat):=limited (Poly.poly (w-1)) (B^(w-1)) n k
def passed (l : Layer):=dig (weight (alphabet l) (lengthAt l) 2) (sumAt l)
def combinedCount (l : Layer) (u : Nat) :=
 dig (weight (alphabet l) (lengthAt l - 7) 2 *
   (Poly.poly (threshold l)^4 * Poly.poly u^3)) (sumAt l)

def noFold (l : Layer) :=
 if l = 3 then
   dig (weight (alphabet l) (lengthAt l - 7) 2 * Poly.poly (threshold l)^7) (sumAt l)
 else
   dig (weight (alphabet l) (lengthAt l - 7 + 4) 2 * Poly.poly 2^3) (sumAt l) +
   combinedCount l (threshold l + 2) - combinedCount l 2
theorem numbers : ∀ l : Layer,
  passed l - noFold l=nUsable l∧threshold l < alphabet l ∧
  7 ≤ lengthAt l∧nUsable l ≤ nRanks l:=by
 simp only [passed,noFold,combinedCount,weight,two_starts]
 decide +kernel
end A156.Usable
end
section
namespace A156.Usable
open A156.Flow A156.Poly
theorem lower (size : Nat→ Nat) (fuel d r : Nat) : d ≤ (select size fuel d r).1:=by
 induction fuel generalizing d r with
 | zero=>exact Nat.le_refl d
 | succ k ih =>
   rw [select]
   split
   · exact Nat.le_refl d
   · exact Nat.le_trans (Nat.le_succ _) (ih _ _)
theorem select_inj (size : Nat→ Nat) (fuel d : Nat) {r s : Nat}
    (h : select size fuel d r=select size fuel d s) : r=s:=by
  induction fuel generalizing d r s with
  | zero=>exact (Prod.mk.inj h).2
  | succ k ih =>
    by_cases x : r < size d <;> by_cases y : s < size d
    · rw [select,select,if_pos x,if_pos y] at h
      exact (Prod.mk.inj h).2
    · rw [select,select,if_pos x,if_neg y] at h
      have e:=lower size k (d+1) (s-size d)
      rw [← h] at e
      exact False.elim (Nat.not_succ_le_self _ e)
    · rw [select,select,if_neg x,if_pos y] at h
      have e:=lower size k (d+1) (r-size d)
      rw [h] at e
      exact False.elim (Nat.not_succ_le_self _ e)
    · rw [select,select,if_neg x,if_neg y] at h
      have e:=ih (d+1) h
      omega
def stepSize (w u a n j d : Nat) :=
 if d ≤ j then count (tables w u a) n (j-d) else 0
theorem half_step (w u a n j r : Nat) (hn : n+1 ≤ a) (hj : j ≤ u)
   (hr : r < count (tables w u a) (n+1) j) :
   let q:=select (stepSize w u a n j) w 0 r
   q.2 < count (tables w u a) n (j-q.1):=by
 have hc : count (tables w u a) (n+1) j =
     span (stepSize w u a n j) 0 (min (j+1) w):=by
   rw [stable _ _ _ _ _ hn,recurrence _ _ _ _ hj,span]
   apply sigma_eq
   intro i hi
   rw [Nat.zero_add,stepSize,if_pos (by omega),stable _ _ a n _ (by omega)]
 rw [hc] at hr
 have e:=(selected _ _ _ w _ (show min (j+1) w ≤ w + 1 by omega) hr).2.2
 unfold stepSize at e
 split at e
 · exact e
 · exact False.elim (Nat.not_lt_zero _ e)
theorem half_inj (w u a n j : Nat) {r s : Nat} (hn : n ≤ a) (hj : j ≤ u)
    (hr : r < count (tables w u a) n j) (hs : s < count (tables w u a) n j)
    (h : half (tables w u a) w n j r=half (tables w u a) w n j s) : r=s:=by
  induction n generalizing j r s with
  | zero =>
    rw [stable _ _ _ _ _ hn,start_count] at hr hs
    split at hr <;> split at hs <;> omega
  | succ n ih =>
    let sz:=stepSize w u a n j
    let x:=select sz w 0 r
    let y:=select sz w 0 s
    let next:=half (tables w u a) w n
    change x.1 :: next (j-x.1) x.2=y.1 :: next (j-y.1) y.2 at h
    obtain ⟨h1,h2⟩:=List.cons.inj h
    have a1 : x.2 < count (tables w u a) n (j-x.1):=half_step w u a n j r hn hj hr
    have a2 : y.2 < count (tables w u a) n (j-y.1):=half_step w u a n j s hn hj hs
    rw [h1] at a1 h2
    exact select_inj sz w 0 (Prod.ext h1 (ih _ (by omega) (by omega) a1 a2 h2))
def split (l : Layer) (r : Nat):=select (bin l) (sumAt l) 0 r
def factor (l : Layer) (j : Nat):=count (grid l) (right l) (sumAt l-j)
def front (l : Layer) (j q : Nat) :=
 half (grid l) (alphabet l) (left l) j (q / factor l j)
def back (l : Layer) (j q : Nat) :=
 half (grid l) (alphabet l) (right l) (sumAt l-j) (q % factor l j)
structure Domain (l : Layer) (j q : Nat) : Prop where
 sum : j ≤ sumAt l
 before : q / factor l j < count (grid l) (left l) j
 after : q % factor l j < factor l j
theorem split_domain (l : Layer) (r : Nat) (hr : r < nRanks l) :
   Domain l (split l r).1 (split l r).2:=by
 have h : r < span (bin l) 0 (sumAt l+1):=by
   simpa only [span,Nat.zero_add,exact_population] using hr
 have hq:=selected (bin l) 0 (sumAt l+1) (sumAt l) r (Nat.le_refl _) h
 have e : (split l r).2 < count (grid l) (left l) (split l r).1 * factor l (split l r).1 :=
   hq.2.2
 refine ⟨Nat.le_of_lt_succ (by simpa only [Nat.zero_add,split,Nat.succ_eq_add_one] using hq.2.1),?_,?_⟩
 · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact e)
 · exact Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt e))
theorem split_inj (l : Layer) {j k q p : Nat} (a : Domain l j q) (b : Domain l k p)
    (h : front l j q ++ back l j q=front l k p ++ back l k p) :
    (j,q)=(k,p):=by
  have ha : OK (alphabet l) (left l) j (front l j q) :=
    half_ok _ _ (left l) _ _ _ (Nat.le_refl _) a.sum a.before
  have hb : OK (alphabet l) (left l) k (front l k p) :=
    half_ok _ _ (left l) _ _ _ (Nat.le_refl _) b.sum b.before
  have e:=List.append_inj_left h (ha.length.trans hb.length.symm)
  have f:=List.append_inj_right h (ha.length.trans hb.length.symm)
  have eq : j=k:=ha.sum.symm.trans ((congrArg List.sum e).trans hb.sum)
  subst k
  have e1:=half_inj (alphabet l) (sumAt l) (left l) (left l) j
    (Nat.le_refl _) a.sum a.before b.before e
  have e2:=half_inj (alphabet l) (sumAt l) (left l) (right l) (sumAt l-j)
    (split_shape l).2 (Nat.sub_le _ _) a.after b.after f
  have v:=Nat.mod_add_div q (factor l j)
  rw [e2,e1,Nat.mod_add_div] at v
  rw [v]
theorem unrank_inj (l : Layer) {r s : Nat} (hr : r < nRanks l) (hs : s < nRanks l)
    (e : unrank l r=unrank l s) : r=s :=
  select_inj (bin l) (sumAt l) 0 (split_inj l (split_domain l r hr) (split_domain l s hs) e)
end A156.Usable
end
section
namespace A156.Usable
open A156.Poly
abbrev Word:=List Nat
abbrev Family:=List Word
def extend : Nat→ Family→ Family
 | 0,_=>[]
 | w+1,xs=>extend w xs ++ xs.map (w :: ·)
def words (w : Nat) : Nat→ Family
 | 0=>[[]]
 | n+1=>extend w (words w n)
theorem length_extend (w : Nat) (xs : Family) : (extend w xs).length=w*xs.length:=by
 induction w with
 | zero=>simp [extend]
 | succ w ih=>rw [extend,List.length_append,ih,List.length_map,Nat.succ_mul]
theorem length_words (w n : Nat) : (words w n).length=w^n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [words,length_extend,ih,Nat.pow_succ']
theorem mem_extend (w : Nat) (xs : Family) (v : Word) :
   v ∈ extend w xs ↔ ∃ d < w,∃ t ∈ xs,v=d :: t:=by
 induction w with
 | zero=>simp [extend]
 | succ w ih =>
   rw [extend,List.mem_append,ih,List.mem_map]
   constructor
   · rintro (⟨d,hd,t,ht,e⟩ | ⟨t,ht,e⟩)
     · exact ⟨d,by omega,t,ht,e⟩
     · exact ⟨w,by omega,t,ht,e.symm⟩
   · rintro ⟨d,hd,t,ht,e⟩
     by_cases h : d=w
     · subst d; exact .inr ⟨t,ht,e.symm⟩
     · exact .inl ⟨d,by omega,t,ht,e⟩
theorem mem_words (w n : Nat) (v : Word) :
   v ∈ words w n ↔ v.length=n ∧ ∀ a ∈ v,a < w:=by
 induction n generalizing v with
 | zero=>cases v <;> simp [words]
 | succ n ih =>
   rw [words,mem_extend]
   constructor
   · rintro ⟨d,hd,t,ht,rfl⟩
     obtain ⟨e,b⟩:=(ih _).mp ht
     exact ⟨congrArg Nat.succ e,by simp [hd]; exact b⟩
   · rintro ⟨he,hb⟩
     cases v with
     | nil=>contradiction
     | cons d t =>
       exact ⟨d,hb d List.mem_cons_self,t,(ih _).mpr
         ⟨Nat.succ.inj he,fun a ha=>hb a (List.mem_cons_of_mem _ ha)⟩,rfl⟩
def monomials (ns : List Nat):=(ns.map fun n=>B^n).sum
theorem monomial (a i : Nat) : dig (B^a) i=if a=i then 1 else 0:=by
 rcases Nat.lt_trichotomy a i with h|e|h
 · rw [dig,Nat.div_eq_of_lt (Nat.pow_lt_pow_right wide h),Nat.zero_mod,if_neg (by omega)]
 · subst a
   rw [dig,Nat.div_self (Nat.pow_pos pos),Nat.mod_eq_of_lt wide,if_pos rfl]
 · obtain ⟨r,he⟩:=Nat.exists_eq_add_of_le (show i+1 ≤ a from h)
   rw [if_neg (by omega),dig,he,show i+1+r=i+(r+1) by omega,Nat.pow_add,
       Nat.mul_div_cancel_left _ (Nat.pow_pos pos),Nat.pow_succ',Nat.mul_mod_right]
theorem sum_mod (ns : List Nat) (m : Nat) :
  pack m (fun i=>ns.count i) % B^m=monomials ns % B^m:=by
 induction ns with
 | nil =>
  have h : (fun i=>([] : List Nat).count i)=dig 0:=by
   funext i; simp [dig]
  rw [h,reconstruct,Nat.zero_mod,Nat.zero_mod]
  rfl
 | cons a ns ih =>
  have h : (fun i=>(a::ns).count i) =
    (fun i=>1*dig (B^a) i + ns.count i):=by
   funext i
   simp only [List.count_cons,monomial,Nat.one_mul,beq_iff_eq,Nat.add_comm]
  rw [h,linear,Nat.one_mul,reconstruct,← Nat.add_mod_mod _ _ (B^m),ih,
   Nat.add_mod_mod,Nat.mod_add_mod]
  rfl
theorem multiplicity (ns : List Nat) (small : ns.length < B) (i : Nat) :
   dig (monomials ns) i=ns.count i:=by
 have h : pack (i+1) (fun j=>ns.count j) % (B^i*B)=monomials ns % (B^i*B):=by
   rw [← Nat.pow_succ]; exact sum_mod _ _
 have e:=congrArg (· / B^i) h
 rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at e
 refine e.symm.trans (extract _ _ _ (Nat.lt_succ_self _) ?_)
 intro j _
 exact Nat.lt_of_le_of_lt List.count_le_length small
def mass (xs : Family) (p : Word→ Bool) :=
 monomials ((xs.filter p).map List.sum)
def summed (k : Nat) (xs : Family):=xs.filter fun v=>v.sum == k
theorem coefficient (xs : Family) (p : Word→ Bool) (hx : xs.length < B) (k : Nat) :
  dig (mass xs p) k=((summed k xs).filter p).length:=by
 have h : ((xs.filter p).map List.sum).length < B:=by
  rw [List.length_map]
  exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) hx
 rw [mass,multiplicity _ h,List.count_eq_countP,List.countP_eq_length_filter,
  List.filter_map,List.length_map,summed,List.filter_filter,List.filter_filter]
 simp only [Function.comp_def,Bool.and_comm]
theorem mass_append (xs ys : Family) (p : Word→ Bool) :
  mass (xs ++ ys) p=mass xs p + mass ys p:=by
 simp [mass,monomials]
theorem mass_cons (xs : Family) (p : Word→ Bool) (d : Nat) :
   mass (xs.map (d::·)) p=B^d * mass xs (fun ys=>p (d::ys)):=by
 induction xs with
 | nil=>simp [mass,monomials]
 | cons y ys ih =>
   by_cases h : p (d::y)=true <;>
     simp only [mass,monomials,List.map_cons,List.filter_cons,h,
       if_true,List.sum_cons,Nat.pow_add,Nat.mul_add] at * <;>
     simp_all
end A156.Usable
end
section
namespace A156.Usable
open A156.Poly
theorem poly_next (n : Nat) : poly (n+1)=poly n + B^n:=by
 induction n with
 | zero=>simp [poly]
 | succ n ih =>
   rw [poly,ih,Nat.mul_add,Nat.pow_succ',← Nat.add_assoc]
   exact congrArg (· + B * B^n) ih
theorem none_mass (xs : Family) : mass xs (fun _=>false)=0:=by
 rw [mass,List.filter_eq_nil_iff.mpr (by simp)]
 rfl
theorem extend_mass (w t : Nat) (le : t ≤ w) (xs : Family)
   (p q : Word→ Bool) (same : ∀ d < w,∀ v,p (d::v)=if d < t then q v else false) :
   mass (extend w xs) p=poly t * mass xs q:=by
 induction w generalizing t with
 | zero =>
   rw [show t=0 by omega]
   simp [extend,poly,mass,monomials]
 | succ w ih =>
   rw [extend,mass_append,mass_cons]
   by_cases h : t ≤ w
   · have e : (fun v=>p (w :: v))=fun _=>false:=by
       funext v
       rw [same _ (by omega),if_neg (by omega)]
     rw [e,none_mass,Nat.mul_zero,Nat.add_zero]
     exact ih t h fun d hd=>same _ (by omega)
   · have he : t = w+1 := by omega
     subst t
     have e : (fun v=>p (w :: v))=q:=by
       funext v
       rw [same _ (by omega),if_pos (by omega)]
     have e' : ∀ d < w, ∀ v, p (d :: v) = if d < w then q v else false := by
       intro d hd v
       rw [same _ (by omega),if_pos (by omega),if_pos hd]
     rw [e,ih w (Nat.le_refl _) e',poly_next,Nat.add_mul]
def narrow (t : Nat) (v : Word):=v.all (fun d=>decide (d < t))
theorem narrow_mass (w t n : Nat) (h : t ≤ w) :
  mass (words w n) (narrow t)=poly t ^ n:=by
 induction n with
 | zero=>rfl
 | succ n ih =>
  rw [words,Nat.pow_succ',← ih]
  apply extend_mass _ _ h
  intro d hd v
  by_cases e : d < t <;> simp [narrow,e]
def starts (w k : Nat) (v : Word):=decide (v.count (w-1) ≤ k)
def prefixOK (w a t k : Nat) (v : Word):=starts w k v && narrow t (v.drop a)
theorem prefix_zero (w t k : Nat) (lt : t < w) :
   prefixOK w 0 t k = narrow t := by
 funext v
 by_cases h : narrow t v=true
 · have hm : ¬w-1 ∈ v:=by
     intro e
     have hv:=List.all_eq_true.mp h _ e
     have hh : w-1 < t:=of_decide_eq_true hv
     omega
   simp [prefixOK,starts,List.count_eq_zero_of_not_mem hm]
 · simp [prefixOK,Bool.eq_false_iff.mpr h]
theorem prefix_small (w a t k : Nat) (xs : Family) :
  mass (extend (w-1) xs) (prefixOK w (a+1) t k) =
   poly (w-1) * mass xs (prefixOK w a t k):=by
 apply extend_mass _ _ (Nat.le_refl _)
 intro d hd v
 simp [prefixOK,starts,List.count_cons_of_ne (by omega : d ≠ w-1),hd]
theorem prefix_mass (w a s t k : Nat) (lt : t < w) :
   mass (words w (a+s)) (prefixOK w a t k)=weight w a k * poly t ^ s:=by
 induction a generalizing k with
 | zero =>
   rw [Nat.zero_add,prefix_zero _ _ _ lt,narrow_mass _ _ _ (Nat.le_of_lt lt),weight,
       limited,Nat.one_mul]
 | succ a ih =>
   have step (xs : Family) : extend w xs=extend (w-1) xs ++ xs.map ((w-1) :: ·):=by
     have e:=Nat.sub_add_cancel (show 1 ≤ w by omega)
     exact (congrArg (fun m=>extend m xs) e).symm.trans (by rw [extend])
   rw [Nat.succ_add,words,step,mass_append,prefix_small,ih,mass_cons]
   cases k with
   | zero =>
     have e : (fun v=>prefixOK w (a+1) t 0 ((w-1)::v))=fun _=>false:=by
       funext v; simp [prefixOK,starts]
     rw [e,none_mass,Nat.mul_zero,Nat.add_zero,weight,weight,limited,Nat.mul_assoc]
   | succ k =>
     have e : (fun v=>prefixOK w (a+1) t (k+1) ((w-1)::v))=prefixOK w a t k:=by
       funext v; simp [prefixOK,starts]
     rw [e,ih,weight,weight,weight,limited,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
theorem starts_mass (w n k : Nat) (hw : 0 < w) :
  mass (words w n) (starts w k)=weight w n k:=by
 have r:=prefix_mass w n 0 0 k hw
 rw [Nat.add_zero,Nat.pow_zero,Nat.mul_one] at r
 have eq : (words w n).filter (starts w k) =
   (words w n).filter (prefixOK w n 0 k):=by
  apply List.filter_congr
  intro v hv
  have len:=((mem_words w n v).mp hv).1
  simp [prefixOK,List.drop_eq_nil_of_le (Nat.le_of_eq len),narrow]
 exact (congrArg (fun ys : Family=>monomials (ys.map List.sum)) eq).trans r
end A156.Usable
end
section
namespace A156.Usable
open A156.Flow A156.Poly
def book (l : Layer):=words (alphabet l) (lengthAt l)
def fixed (l : Layer):=summed (sumAt l) (book l)
def ranked (l : Layer):=(List.range (nRanks l)).map (unrank l)
theorem small (l : Layer) : (book l).length < B:=by
 rw [book,length_words]
 have h:=Nat.mul_le_mul_right (alphabet l ^ lengthAt l) (show 1 ≤ sumAt l + 1 by omega)
 rw [Nat.one_mul] at h
 exact Nat.lt_of_le_of_lt h (numeric l).2.1
theorem fixed_length (l : Layer) : (fixed l).length=nRanks l:=by
 have e:=coefficient (book l) (narrow (alphabet l)) (small l) (sumAt l)
 have hold : (fixed l).filter (narrow (alphabet l))=fixed l:=by
  apply List.filter_eq_self.mpr
  intro a ha
  have v:=(mem_words _ _ _).mp (List.mem_filter.mp ha).1
  exact List.all_eq_true.mpr fun i hi=>decide_eq_true (v.2 i hi)
 change dig (mass (words (alphabet l) (lengthAt l)) (narrow (alphabet l))) _ =
  ((fixed l).filter _).length at e
 rw [narrow_mass _ _ _ (Nat.le_refl _),hold,(numeric l).1] at e
 exact e.symm
theorem ranked_nodup (l : Layer) : (ranked l).Nodup:=by
 have aux (xs : List Nat) (h : xs.Nodup) (ok : ∀ i ∈ xs,i < nRanks l) :
     (xs.map (unrank l)).Nodup:=by
   induction xs with
   | nil=>exact List.nodup_nil
   | cons a xs ih =>
     obtain ⟨fresh,nd⟩:=List.nodup_cons.mp h
     rw [List.map_cons,List.nodup_cons]
     constructor
     · intro mem
       obtain ⟨i,hi,e⟩:=List.mem_map.mp mem
       have eq:=unrank_inj l (ok i (List.mem_cons_of_mem _ hi))
         (ok a List.mem_cons_self) e
       exact fresh (eq ▸ hi)
     · exact ih nd (fun i h=>ok i (List.mem_cons_of_mem _ h))
 exact aux _ List.nodup_range fun _ hi=>List.mem_range.mp hi
theorem covered (l : Layer) : ranked l ⊆ fixed l:=by
 intro a ha
 obtain ⟨r,hr,rfl⟩:=List.mem_map.mp ha
 have h:=unrank_ok l r (List.mem_range.mp hr)
 exact List.mem_filter.mpr ⟨(mem_words _ _ _).mpr ⟨h.length,h.bound⟩,beq_iff_eq.mpr h.sum⟩
theorem subset_permutation (xs ys : Family) (sub : xs ⊆ ys) (nd : xs.Nodup)
  (eq : xs.length=ys.length) : xs.Perm ys:=by
 induction xs generalizing ys with
 | nil =>
  have hy:=List.eq_nil_of_length_eq_zero eq.symm
  rw [hy]
 | cons x xs ih =>
  have h:=List.perm_cons_erase (sub (List.mem_cons_self (a:=x)))
  obtain ⟨e,f⟩:=List.nodup_cons.mp nd
  have sub' : xs ⊆ ys.erase x := by
   intro a ha
   have ne : a ≠ x:=by intro p; cases p; exact e ha
   exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ ha))
  have ll:=Nat.succ.inj (eq.trans h.length_eq)
  exact (List.Perm.cons x (ih _ sub' f ll)).trans h.symm
theorem traversal (l : Layer) : (ranked l).Perm (fixed l):=by
 apply subset_permutation _ _ (covered l) (ranked_nodup l)
 rw [ranked,List.length_map,List.length_range,fixed_length]
end A156.Usable
end
section
namespace A156.Usable
open A156.Poly A156.Flow
/-- The first four folds cover ordinary tips. The three remaining folds
also absorb the four intermediate tips in the last two steps. -/
def bands (t u m : Nat) (v : Word) :=
 narrow t (v.take m) && narrow u (v.drop m)
def bounded (w a t u k : Nat) (v : Word) :=
 starts w k v && bands t u 4 (v.drop a)

theorem bands_mass (w t u a b : Nat) (ht : t ≤ w) (hu : u ≤ w) :
    mass (words w (a+b)) (bands t u a) = Poly.poly t ^ a * Poly.poly u ^ b := by
 induction a with
 | zero =>
   have h : bands t u 0 = narrow u := by funext v; simp [bands,narrow]
   rw [Nat.zero_add,h,narrow_mass _ _ _ hu,Nat.pow_zero,Nat.one_mul]
 | succ a ih =>
   rw [Nat.succ_add,words,Nat.pow_succ',Nat.mul_assoc,← ih]
   apply extend_mass _ _ ht
   intro d hd v
   by_cases h : d < t <;> simp [bands,narrow,h]

theorem bounded_zero (w t u k : Nat) (ht : t < w) (hu : u < w) :
    bounded w 0 t u k = bands t u 4 := by
 funext v
 by_cases h : bands t u 4 v=true
 · have hm : ¬w-1 ∈ v := by
     intro hm
     have hh:=Bool.and_eq_true_iff.mp h
     rw [← List.take_append_drop 4 v] at hm
     rcases List.mem_append.mp hm with hin|hin
     · have x : w-1 < t:=of_decide_eq_true (List.all_eq_true.mp hh.1 _ hin)
       omega
     · have x : w-1 < u:=of_decide_eq_true (List.all_eq_true.mp hh.2 _ hin)
       omega
   simp [bounded,starts,List.count_eq_zero_of_not_mem hm]
 · simp [bounded,Bool.eq_false_iff.mpr h]

theorem bounded_small (w a t u k : Nat) (xs : Family) :
  mass (extend (w-1) xs) (bounded w (a+1) t u k) =
   Poly.poly (w-1) * mass xs (bounded w a t u k):=by
 apply extend_mass _ _ (Nat.le_refl _)
 intro d hd v
 simp [bounded,starts,List.count_cons_of_ne (by omega : d ≠ w-1),hd]

theorem bounded_mass (w a t u k : Nat) (ht : t < w) (hu : u < w) :
   mass (words w (a+7)) (bounded w a t u k) =
    weight w a k * (Poly.poly t ^ 4 * Poly.poly u ^ 3) := by
 induction a generalizing k with
 | zero =>
   rw [Nat.zero_add,bounded_zero _ _ _ _ ht hu,weight,limited,Nat.one_mul]
   exact bands_mass w t u 4 3 (Nat.le_of_lt ht) (Nat.le_of_lt hu)
 | succ a ih =>
   have step (xs : Family) : extend w xs=extend (w-1) xs ++ xs.map ((w-1) :: ·):=by
     have e:=Nat.sub_add_cancel (show 1 ≤ w by omega)
     exact (congrArg (fun m=>extend m xs) e).symm.trans (by rw [extend])
   rw [Nat.succ_add,words,step,mass_append,bounded_small,ih,mass_cons]
   cases k with
   | zero =>
     have e : (fun v=>bounded w (a+1) t u 0 ((w-1)::v))=fun _=>false:=by
       funext v; simp [bounded,starts]
     rw [e,none_mass,Nat.mul_zero,Nat.add_zero,weight,weight,limited,Nat.mul_assoc]
   | succ k =>
     have e : (fun v=>bounded w (a+1) t u (k+1) ((w-1)::v))=bounded w a t u k:=by
       funext v; simp [bounded,starts]
     rw [e,ih,weight,weight,weight,limited,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]

theorem narrow_range (v : Word) (a n t : Nat) (h : a+n ≤ v.length) :
    narrow t ((v.drop a).take n) = !foldRange v a n t := by
 have hs : ((v.drop a).take n).length=n:=by
   rw [List.length_take,List.length_drop]; omega
 have eq (j : Nat) (hj : j < n) :
     v.getD (a+j) 0=((v.drop a).take n).getD j 0:=by
   simp [List.getD_eq_getElem?_getD,List.getElem?_take,hj,List.getElem?_drop]
 apply Bool.eq_iff_iff.mpr
 rw [narrow,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
 constructor
 · intro hlow hi
   obtain ⟨j,hj,hit⟩:=List.any_eq_true.mp hi
   have hj' : j < n := List.mem_range.mp hj
   have m : j < ((v.drop a).take n).length := by omega
   have low : ((v.drop a).take n)[j] < t :=
     of_decide_eq_true (hlow _ (List.getElem_mem m))
   have high : t ≤ v.getD (a+j) 0:=of_decide_eq_true hit
   rw [eq j hj',List.getD_eq_getElem?_getD,List.getElem?_eq_getElem m] at high
   exact (Nat.not_lt.mpr high) low
 · intro hh x hx
   obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hx
   apply decide_eq_true
   apply Classical.byContradiction
   intro bad
   apply hh
   apply List.any_eq_true.mpr
   refine ⟨j,List.mem_range.mpr (by omega),?_⟩
   apply decide_eq_true
   rw [eq j (by omega),List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
   exact Nat.le_of_not_lt bad

theorem narrow_end (v : Word) (a n t : Nat) (h : a+n = v.length) :
    narrow t (v.drop a) = !foldRange v a n t := by
 have e := narrow_range v a n t (Nat.le_of_eq h)
 rw [List.take_of_length_le (by rw [List.length_drop];omega)] at e
 exact e

theorem fold_mono (v : Word) (a n u : Nat) (h : foldRange v a n (u+2) = true) :
    foldRange v a n 2 = true := by
 obtain ⟨j,hj,hj'⟩ := List.any_eq_true.mp h
 apply List.any_eq_true.mpr
 have e : u+2 ≤ v.getD (a+j) 0 := of_decide_eq_true hj'
 exact ⟨j,hj,decide_eq_true (by omega)⟩

theorem filter_overlap (xs : Family) (p q : Word→Bool) :
    (xs.filter (fun v=>p v || q v)).length + (xs.filter (fun v=>p v && q v)).length =
      (xs.filter p).length + (xs.filter q).length := by
 induction xs with
 | nil => rfl
 | cons v xs ih =>
   cases a:p v <;> cases b:q v <;>
     simp only [List.filter_cons,a,b,Bool.false_or,Bool.true_or,Bool.true_and,Bool.false_and,
      Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

def fails (l : Layer) (v : Word):=starts (alphabet l) 2 v && !foldOK l v

theorem failed_count (l : Layer) :
    ((fixed l).filter (fails l)).length=noFold l:=by
 let w:=alphabet l
 let a:=lengthAt l - 7
 let t:=threshold l
 have he : a+7=lengthAt l:=Nat.sub_add_cancel (numbers l).2.2.1
 have lt : t < w := (numbers l).2.1
 have ht : t+2 < w := by
   change threshold l + 2 < alphabet l
   exact (by decide : ∀ i : Layer,threshold i+2 < alphabet i) l
 have len (v : Word) (hv : v ∈ fixed l) : v.length=lengthAt l :=
    ((mem_words _ _ _).mp (List.mem_filter.mp hv).1).1
 unfold noFold
 split
 · rename_i htop
   have eq : (fixed l).filter (fails l)=(fixed l).filter (prefixOK w a t 2):=by
     apply List.filter_congr
     intro v hv
     have e:=narrow_end v a 7 t (he.trans (len v hv).symm)
     rw [fails,prefixOK,e,foldOK,if_pos htop]
     rfl
   have h:=coefficient (book l) (prefixOK w a t 2) (small l) (sumAt l)
   rw [eq,fixed,← h]
   have b:=prefix_mass w a 7 t 2 lt
   rw [he] at b
   rw [book,b]
 · rename_i hlow
   let f:=prefixOK w (a+4) 2 2
   let g:=bounded w a t (t+2) 2
   have hfg : (fixed l).filter (fails l)=(fixed l).filter (fun v=>f v || g v):=by
     apply List.filter_congr
     intro v hv
     have h:=(he.trans (len v hv).symm)
     have h' : (a+4)+3=v.length:=by omega
     have hh : a+4 ≤ v.length:=by omega
     unfold f g prefixOK bounded bands fails foldOK
     rw [if_neg hlow,List.drop_drop,narrow_end v (a+4) 3 2 h',
        narrow_range v a 4 t hh,narrow_end v (a+4) 3 (t+2) h']
     change (starts w 2 v && !(foldRange v (a+4) 3 2 &&
         (foldRange v a 4 t || foldRange v (a+4) 3 (t+2)))) = _
     cases starts w 2 v <;> cases foldRange v (a+4) 3 2 <;>
       cases foldRange v a 4 t <;> cases foldRange v (a+4) 3 (t+2) <;> rfl
   have hand : (fixed l).filter (fun v=>f v && g v)=(fixed l).filter (bounded w a t 2 2):=by
     apply List.filter_congr
     intro v hv
     have h:=(he.trans (len v hv).symm)
     have h' : (a+4)+3=v.length:=by omega
     unfold f g prefixOK bounded bands
     rw [List.drop_drop,narrow_end v (a+4) 3 2 h',narrow_end v (a+4) 3 (t+2) h']
     have hm:=fold_mono v (a+4) 3 t
     cases starts w 2 v <;> cases h1:foldRange v (a+4) 3 2 <;>
        cases narrow t ((v.drop a).take 4) <;>
        cases h2:foldRange v (a+4) 3 (t+2) <;> first | rfl | exact absurd (hm h2) (by simp [h1])
   have hc (u : Nat) (hu : u < w) :
       ((fixed l).filter (bounded w a t u 2)).length = combinedCount l u := by
     have h:=coefficient (book l) (bounded w a t u 2) (small l) (sumAt l)
     have b:=bounded_mass w a t u 2 lt hu
     rw [he] at b
     rw [fixed,← h,book,b]
     rfl
   have hf : ((fixed l).filter f).length =
       dig (weight w (a+4) 2 * Poly.poly 2 ^ 3) (sumAt l) := by
     have h:=coefficient (book l) f (small l) (sumAt l)
     have b:=prefix_mass w (a+4) 3 2 2 (by omega)
     rw [show (a+4)+3=lengthAt l by omega] at b
     rw [fixed,← h,book]
     exact congrArg (fun x=>dig x (sumAt l)) b
   have e:=filter_overlap (fixed l) f g
   rw [← hfg,hand,hc 2 (by omega),hf,show g=bounded w a t (t+2) 2 by rfl,hc _ ht] at e
   exact Nat.eq_sub_of_add_eq e

theorem starts_count (l : Layer) :
  ((fixed l).filter (starts (alphabet l) 2)).length=passed l:=by
 have h:=coefficient (book l) (starts (alphabet l) 2) (small l) (sumAt l)
 rw [fixed,← h,book,starts_mass _ _ _ (numeric l).2.2]
 rfl
theorem partition (l : Layer) (xs : Family) :
  (xs.filter (usable l)).length + (xs.filter (fails l)).length =
   (xs.filter (starts (alphabet l) 2)).length:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  have e : usable l=fun v=>foldOK l v && starts (alphabet l) 2 v:=rfl
  have f : fails l=fun v=>starts (alphabet l) 2 v && !(foldOK l v):=rfl
  rw [List.filter_cons,List.filter_cons,List.filter_cons]
  cases a : starts (alphabet l) 2 x <;> cases b : foldOK l x <;>
   simp [e,f,a,b] at ih ⊢ <;> omega
theorem exact_words (l : Layer) : ((fixed l).filter (usable l)).length=nUsable l:=by
 have e:=partition l (fixed l)
 rw [failed_count,starts_count] at e
 have c:=(numbers l).1
 omega
theorem exact_usable (l : Layer) :
  ((List.range (nRanks l)).filter (fun r=>usable l (unrank l r))).length=nUsable l:=by
 have h:=((traversal l).filter (usable l)).length_eq
 rw [ranked,List.filter_map,List.length_map,exact_words] at h
 exact h
end A156.Usable
end
section
namespace A156.Usable
open A156.Flow A156.Sampling
def radix (l : Layer):=Codec.carryRad (layerSlot l)
def goal (l : Layer) (nd : Node):=nd.toNat % radix l
def hit (l : Layer) (nd : Node) (z : Answer):=below l z∧grant l z=goal l nd
instance (l : Layer) (nd : Node) (z : Answer) : Decidable (hit l nd z) :=
 by unfold hit; infer_instance
abbrev Upper:=Fin (2^112)
abbrev Bucket:=Fin 95325
def input (l : Layer) (nd : Node) (u : Upper) (k : Bucket) (r : Nat) : Answer :=
 BitVec.ofNat 256 (r + nRanks l * (goal l nd + radix l * k.val) + 2^144 * u.val)
theorem rad_pos (l : Layer) : 0 < radix l:=by unfold radix; cases layerSlot l <;> decide
theorem pair_lt {a b i j : Nat} (hi : i < a) (hj : j < b) : i + a*j < a*b:=by
  have e:=Nat.mul_le_mul_left a (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at e
  omega
theorem input_ok (l : Layer) (nd : Node) (u : Upper) (k : Bucket) (r : Nat) (hr : r < nRanks l) :
   let z:=input l nd u k r
   hit l nd z∧rank l z=r∧low144 z / nRanks l / radix l=k.val ∧
     z.toNat / 2^144=u.val:=by
 let y:=goal l nd + radix l * k.val
 let x:=r + nRanks l * y
 have hg : goal l nd < radix l:=Nat.mod_lt _ (rad_pos l)
 have hx : x < 95325 * radix l * nRanks l:=by
   rw [Nat.mul_comm _ (nRanks l),Nat.mul_comm 95325]
   exact pair_lt hr (pair_lt hg k.isLt)
 have hm : x < 2^144:=Nat.lt_trans hx (wots_limits l).2.2.2
 have hz : x + 2^144 * u.val < 2^256 :=
   Nat.lt_of_lt_of_eq (pair_lt hm u.isLt) (by decide +kernel)
 let z:=input l nd u k r
 have val : z.toNat=x + 2^144 * u.val :=
   (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hz)
 have low : low144 z=x:=by
   rw [low144,val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]
 have a : low144 z / nRanks l=y:=by
   rw [low]
   unfold x
   rw [Nat.add_mul_div_left _ _ (wots_limits l).1,Nat.div_eq_of_lt hr,Nat.zero_add]
 refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
 · change low144 z < 95325 * radix l * nRanks l
   rw [low]
   exact hx
 · change low144 z / nRanks l % radix l=goal l nd
   rw [a]
   unfold y
   rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hg]
 · change low144 z % nRanks l=r
   rw [low]
   unfold x
   rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
 · change low144 z / nRanks l / radix l=k.val
   rw [a]
   unfold y
   rw [Nat.add_mul_div_left _ _ (rad_pos l),Nat.div_eq_of_lt hg,Nat.zero_add]
 · change z.toNat / 2^144=_
   rw [val,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hm,Nat.zero_add]
theorem all_hits (l : Layer) (nd : Node) (z : Answer) :
   hit l nd z ↔ ∃ (u : Upper) (k : Bucket) (r : Nat),r < nRanks l∧input l nd u k r=z:=by
 constructor
 · rintro ⟨cut,eq⟩
   have hu : z.toNat / 2^144 < 2^112 :=
     Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq z.isLt (by decide +kernel))
   have hk : low144 z / nRanks l / radix l < 95325 :=
     (Nat.div_lt_iff_lt_mul (rad_pos l)).mpr
       ((Nat.div_lt_iff_lt_mul (wots_limits l).1).mpr cut)
   refine ⟨⟨_,hu⟩,⟨_,hk⟩,rank l z,Nat.mod_lt _ (wots_limits l).1,?_⟩
   unfold input
   rw [← eq]
   change BitVec.ofNat 256 ((low144 z % nRanks l) + nRanks l *
     (low144 z/nRanks l % radix l + radix l*(low144 z/nRanks l/radix l)) +
     2^144*(z.toNat/2^144))=z
   rw [Nat.mod_add_div,Nat.mod_add_div,low144,Nat.mod_add_div]
   simp
 · rintro ⟨u,k,r,hr,rfl⟩
   exact (input_ok l nd u k r hr).1
theorem unique_hit (l : Layer) (nd : Node) {u v : Upper} {k j : Bucket} {r s : Nat}
    (hr : r < nRanks l) (hs : s < nRanks l) (eq : input l nd u k r=input l nd v j s) :
    u=v∧k=j∧r=s:=by
  obtain ⟨_,a,b,c⟩:=input_ok l nd u k r hr
  obtain ⟨_,d,e,f⟩:=input_ok l nd v j s hs
  rw [eq] at a b c
  exact ⟨Fin.ext (c.symm.trans f),Fin.ext (b.symm.trans e),a.symm.trans d⟩
theorem miss_iff (l : Layer) (nd : Node) (z : Answer) :
  judge l nd z = .miss ↔ ¬hit l nd z:=by
 change (if hit l nd z then
  if usable l (unrank l (rank l z)) then Decision.take else .refuse
  else .miss) = .miss ↔ _
 by_cases h : hit l nd z <;> simp [h]
 split <;> simp
theorem hit_decision (l : Layer) (nd : Node) (u : Upper) (k : Bucket) (r : Nat)
  (hr : r < nRanks l) : judge l nd (input l nd u k r) =
   if usable l (unrank l r) then .take else .refuse:=by
 obtain ⟨hit',e,_⟩:=input_ok l nd u k r hr
 unfold hit goal radix at hit'
 rw [judge,if_pos hit',e]
theorem count_take (l : Layer) (nd : Node) (u : Upper) (k : Bucket) :
  ((List.range (nRanks l)).filter (fun r =>
   decide (judge l nd (input l nd u k r) = .take))).length=nUsable l:=by
 rw [← exact_usable]
 apply congrArg List.length
 apply List.filter_congr
 intro r hr
 rw [hit_decision _ _ _ _ _ (List.mem_range.mp hr)]
 cases usable l (unrank l r) <;> decide
theorem count_refuse (l : Layer) (nd : Node) (u : Upper) (k : Bucket) :
  ((List.range (nRanks l)).filter (fun r =>
   decide (judge l nd (input l nd u k r) = .refuse))).length=nRanks l - nUsable l:=by
 let t (r : Nat):=decide (judge l nd (input l nd u k r) = .take)
 let f (r : Nat):=decide (judge l nd (input l nd u k r) = .refuse)
 have e (xs : List Nat) (b : ∀ x ∈ xs,x < nRanks l) :
   (xs.filter t).length + (xs.filter f).length=xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
   have p:=ih (fun a ha=>b _ (List.mem_cons_of_mem _ ha))
   rw [List.filter_cons,List.filter_cons]
   have z : (t x=true∧f x=false)∨(t x=false∧f x=true):=by
    unfold t f
    rw [hit_decision _ _ _ _ _ (b x List.mem_cons_self)]
    cases usable l (unrank l x) <;> decide
   rcases z with ⟨u,v⟩|⟨u,v⟩ <;> simp [u,v] <;> omega
 have n:=e (List.range (nRanks l)) (fun _ h=>List.mem_range.mp h)
 have q : ((List.range (nRanks l)).filter t).length=nUsable l:=count_take l nd u k
 rw [q,List.length_range] at n
 change ((List.range (nRanks l)).filter f).length=_
 omega
end A156.Usable
end

