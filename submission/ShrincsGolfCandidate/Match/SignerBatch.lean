-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SignerLazy

/-! # Second phase, and the whole search for every hash (`SignerBatch.lean`) -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_pure asked_hQuery)
open ShrincsGolfCandidate.Match (disc newp tauH prs lon lt_tauH disc_prefix mem_disc mem_prs prs_map prs_nodup count_map_eq_one disc_nodup)

attribute [local irreducible] merkleNodeOf

section
variable (h : Hash) (c : Ctx)

theorem eval_forL {α β : Type} (f : α → OracleComp HashSpec β) : ∀ as, evalWithAnswerFn h (forL f as) = as.map fun a => evalWithAnswerFn h (f a)
  | [] => rfl
  | a :: as => by rw [forL]; simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_forL f as, List.map_cons]
theorem asked_forL {α β : Type} (f : α → OracleComp HashSpec β) : ∀ as, asked h (forL f as) = as.flatMap fun a => asked h (f a)
  | [] => rfl
  | a :: as => by rw [forL]; simp only [asked_bind, asked_pure, asked_forL f as, List.append_nil, List.flatMap_cons]

theorem lookup_map {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (g : α → β) (p : α) : ∀ J : List α, (J.map fun x => (x, g x)).lookup p = if p ∈ J then some (g p) else none
  | [] => rfl
  | x :: J => by
    rw [List.map_cons, List.lookup_cons, lookup_map g p J]
    by_cases e : p = x
    · subst e; simp
    · have : (p == x) = false := by simpa using e
      rw [this]; simp [e]

theorem add_spec (plain : Plain c) (k i : Nat) : ∀ (ps J : List (Node × Node)), J.Nodup → ∃ J' : List (Node × Node), evalWithAnswerFn h (addM c k i ps (J.map fun p => (p, jv h c k i p))) = J'.map (fun p => (p, jv h c k i p)) ∧
    J'.Nodup ∧ (∀ x, x ∈ J' ↔ x ∈ J ∨ x ∈ ps) ∧
    (asked h (addM c k i ps (J.map fun p => (p, jv h c k i p))) ++ J.map fun p => c.ask k i 0 p.1 p.2).Perm (J'.map fun p => c.ask k i 0 p.1 p.2)
  | [], J, hJ => ⟨J, rfl, hJ, by simp, by rw [addM]; simp⟩
  | p :: ps, J, hJ => by
    rw [addM, lookup_map]
    by_cases hp : p ∈ J
    · obtain ⟨J', h1, h2, h3, h4⟩ := add_spec plain k i ps J hJ
      rw [if_pos hp, if_pos Option.isSome_some]
      refine ⟨J', h1, h2, fun x => ?_, h4⟩
      rw [h3, List.mem_cons]
      exact ⟨fun a => a.imp id .inr, fun a => a.elim .inl fun a => a.elim (fun e => .inl (e ▸ hp)) .inr⟩
    · have hJ2 : (J ++ [p]).Nodup := List.nodup_append'.2 ⟨hJ, List.nodup_singleton _, fun x hx hx' => hp (List.mem_singleton.1 hx' ▸ hx)⟩
      obtain ⟨J', h1, h2, h3, h4⟩ := add_spec plain k i ps (J ++ [p]) hJ2
      have e : (J.map fun p => (p, jv h c k i p)) ++ [(p, merkleNodeOf (h (c.ask k i 0 p.1 p.2)))] = (J ++ [p]).map fun p => (p, jv h c k i p) := by
        simp only [List.map_append, List.map_singleton, jv, joinOut, finish_plain h c plain]
      rw [if_neg hp, if_neg (by simp)]
      simp only [asked_bind, evalWithAnswerFn_bind, asked_hQuery, evalWithAnswerFn_hQuery, e]
      refine ⟨J', h1, h2, fun x => ?_, List.Perm.trans ?_ h4⟩
      · rw [h3, List.mem_append, List.mem_singleton, List.mem_cons, or_assoc]
      · rw [List.append_assoc]
        refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
        rw [List.map_append]
        exact List.perm_append_comm

theorem map_lone (ex : List Node) (l : List VT) : (lone ex l).map VT.val = lon ex (l.map VT.val) := by
  unfold lone lon
  rw [List.filter_map]; rfl

theorem map_pairs (b : Nat) (L R : List VT) : (pairs b L R).map (Prod.map VT.val VT.val) = prs (agree b) (L.map VT.val) (R.map VT.val) :=
  (prs_map VT.val (agree b) L R).symm
theorem mem_pairs {b : Nat} {L R : List VT} {p : VT × VT} (hp : p ∈ pairs b L R) : p.1 ∈ L ∧ p.2 ∈ R ∧ agree b p.1.val p.2.val = true :=
  (mem_prs (fun x y : VT => agree b x.val y.val) L R p).1 hp

theorem batch_spec (plain : Plain c) : ∀ t k i s, Pre h c t k i s →
    (evalWithAnswerFn h (batchM c t k i s)).1 = E h c t k i ∧ (evalWithAnswerFn h (batchM c t k i s)).2.map VT.val = UV h c t k i ∧
    (∀ u ∈ (evalWithAnswerFn h (batchM c t k i s)).2, Alone h c t k i (Lx h c t k i) u) ∧
    (asked h (batchM c t k i s) ++ (lt s).qs c k i).Perm ((Lx h c t k i).qs c k i)
  | .tip r, k, i, .tip seen, e => by
    obtain ⟨e1, e2⟩ := e
    have sp : List.range seen.length ++ (List.range r).drop seen.length = List.range r := by
      have := List.take_append_drop seen.length (List.range r)
      rwa [List.take_range, min_eq_left e1] at this
    have ev : seen ++ ((List.range r).drop seen.length).map (tv h c k i) = E h c (.tip r) k i := by
      conv_lhs => rw [e2]
      rw [List.length_map, List.length_range, ← List.map_append, sp]; rfl
    rw [batchM]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_hQuery, asked_pure, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure, List.append_nil, eval_forL, asked_forL]
    have eqv : (fun a => merkleNodeOf (h (c.ask k i a (c.lv k i).1 (c.lv k i).2))) = tv h c k i := by
      funext a
      rw [tv, tipOut, finish_plain h c plain]
    rw [eqv]
    change (seen ++ ((List.range r).drop seen.length).map (tv h c k i)) = _ ∧ (lone (seen ++ ((List.range r).drop seen.length).map (tv h c k i))
      ((List.range r).map fun n => VT.low ((seen ++ ((List.range r).drop seen.length).map (tv h c k i)).getD n 0) n 0)).map VT.val = _ ∧
      (∀ u ∈ lone (seen ++ ((List.range r).drop seen.length).map (tv h c k i))
      ((List.range r).map fun n => VT.low ((seen ++ ((List.range r).drop seen.length).map (tv h c k i)).getD n 0) n 0), _) ∧ _
    rw [ev]
    have eg : ((List.range r).map fun n => VT.low ((E h c (.tip r) k i).getD n 0) n 0) = (List.range r).map fun n => VT.low (tv h c k i n) n 0 := by
      refine List.map_congr_left fun n hn => ?_
      have : (E h c (.tip r) k i).getD n 0 = tv h c k i n := by simp [E, List.mem_range.1 hn]
      rw [this]
    rw [eg]
    refine ⟨rfl, ?_, fun u hu => ?_, ?_⟩
    · rw [map_lone, List.map_map]; rfl
    · obtain ⟨hu, hc⟩ := List.mem_filter.1 hu
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hu
      refine ⟨List.mem_range.1 hn, by simp only [tv, tipOut, finish_plain h c plain], hn, fun n' hn' e => ?_⟩
      by_contra hne
      exact (count_map_eq_one (tv h c k i) (List.range r) List.nodup_range n hn).1 (beq_iff_eq.1 hc) n' hn' hne e
    · simp only [lt, Lt.qs, Lx]
      rw [show (((List.range r).drop seen.length).flatMap fun a => [c.ask k i a (c.lv k i).1 (c.lv k i).2]) =
        ((List.range r).drop seen.length).map fun a => c.ask k i a (c.lv k i).1 (c.lv k i).2 from List.map_eq_flatMap.symm, ← List.map_append]
      refine List.Perm.map _ (List.perm_append_comm.trans (List.Perm.of_eq sp))
  | .tip _, _, _, .join .., e => e.elim
  | .join .., _, _, .tip _, e => e.elim
  | .join b n tl tr, k, i, .join seen l r xs ys q, e => by
    obtain ⟨⟨m, hm, e1, e2⟩, pl, pr⟩ := e
    obtain ⟨a1, a2, a3, a4⟩ := batch_spec plain tl (k - 1) (2 * i) l pl
    obtain ⟨b1, b2, b3, b4⟩ := batch_spec plain tr (k - 1) (2 * i + 1) r pr
    rw [batchM]
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil]
    generalize evalWithAnswerFn h (batchM c tl (k - 1) (2 * i) l) = L at a1 a2 a3 ⊢
    generalize evalWithAnswerFn h (batchM c tr (k - 1) (2 * i + 1) r) = R at b1 b2 b3 ⊢
    have hF : dl b n L.1 R.1 = (D h c b tl tr k i).take n := by rw [a1, b1]; rfl
    set C := (pairs b L.2 R.2).take n with hCdef
    have hC : (C.map fun p => (p.1.val, p.2.val)) = (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n := by
      rw [← a2, ← b2, ← map_pairs, ← List.map_take]; rfl
    rw [hF, hC, e1]
    set F := (D h c b tl tr k i).take n with hFdef
    set G := (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1))).take n with hGdef
    obtain ⟨J, j1, j2, j3, j4⟩ := add_spec h c plain k i (F ++ G) ((D h c b tl tr k i).take m) e2
    rw [j1]
    have jm : ∀ x, x ∈ J ↔ x ∈ F ++ G := fun x => by
      rw [j3]
      exact ⟨fun a => a.elim (fun a => List.mem_append_left _ ((List.take_prefix_take_left hm).subset a)) id, .inr⟩
    have jp : J.Perm (F ++ G).dedup := (List.perm_ext_iff_of_nodup j2 (List.nodup_dedup _)).2 fun x => by rw [jm, List.mem_dedup]
    have gv : ∀ x ∈ F ++ G, ((J.map fun p => (p, jv h c k i p)).lookup x).getD 0 = jv h c k i x := fun x hx => by
      rw [lookup_map, if_pos ((jm x).2 hx)]; rfl
    have js : (J.map fun p => (p, jv h c k i p)).map Prod.snd = J.map (jv h c k i) := by rw [List.map_map]; rfl
    have ce : (C.map fun p => VT.up (((J.map fun p => (p, jv h c k i p)).lookup (p.1.val, p.2.val)).getD 0) p.1 p.2 0) =
        C.map fun p => VT.up (jv h c k i (p.1.val, p.2.val)) p.1 p.2 0 := by
      refine List.map_congr_left fun p hp => ?_
      rw [gv _ (List.mem_append_right _ (hC ▸ List.mem_map_of_mem hp))]
    rw [js]
    simp only [ce]
    refine ⟨?_, ?_, fun u hu => ?_, ?_⟩
    · exact List.map_congr_left fun x hx => gv x (List.mem_append_left _ hx)
    · rw [map_lone, List.map_map]
      have : C.map (VT.val ∘ fun p => VT.up (jv h c k i (p.1.val, p.2.val)) p.1 p.2 0) = G.map (jv h c k i) := by
        rw [← hC, List.map_map]; rfl
      rw [this]
      show _ = lon (((F ++ G).dedup).map (jv h c k i)) (G.map (jv h c k i))
      unfold lon
      refine List.filter_congr fun x _ => ?_
      rw [(jp.map (jv h c k i)).count_eq]
    · obtain ⟨hu, hc⟩ := List.mem_filter.1 hu
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
      have pC : (p.1.val, p.2.val) ∈ F ++ G := List.mem_append_right _ (hC ▸ List.mem_map_of_mem (f := fun p : VT × VT => (p.1.val, p.2.val)) hp)
      obtain ⟨m1, m2, m3⟩ := mem_pairs (List.mem_of_mem_take hp)
      refine ⟨m3, by simp only [jv, joinOut, finish_plain h c plain], List.mem_dedup.2 pC, fun p' hp' e => ?_, a3 _ m1, b3 _ m2⟩
      by_contra hne
      exact (count_map_eq_one (jv h c k i) J j2 _ ((jm _).2 pC)).1 (beq_iff_eq.1 hc) p' (jp.mem_iff.2 hp') hne e
    · simp only [lt, Lt.qs, Lx, List.map_map]
      refine List.Perm.trans ?_ (((jp.map fun p => c.ask k i 0 p.1 p.2)).append (a4.append b4))
      refine List.Perm.trans ?_ (j4.append_right _)
      have e5 : ((D h c b tl tr k i).take m).map ((fun p => c.ask k i 0 p.1 p.2) ∘ Prod.fst ∘ fun p => (p, jv h c k i p)) =
          ((D h c b tl tr k i).take m).map fun p => c.ask k i 0 p.1 p.2 := rfl
      rw [e5]
      generalize asked h (addM c k i _ _) = A
      generalize asked h (batchM c tl _ _ _) = A1
      generalize asked h (batchM c tr _ _ _) = A2
      generalize List.map (fun p : Node × Node => c.ask k i 0 p.1 p.2) _ = A3
      generalize Lt.qs c (lt l) _ _ = A4
      generalize Lt.qs c (lt r) _ _ = A5
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append]; omega

/-! ### The whole search -/

/-- **The search, for every hash.** Its calls are the examined inputs of two logs: those of the lazy phase, which then has found a pair, or those of
the second phase. The chosen nodes are alone in the log. -/
theorem search2_spec (plain : Plain c) (b n : Nat) (tl tr : Tr) (k : Nat) : ∃ La Lb : Lt,
    (asked h (searchM c (.join b n tl tr) k)).Perm (La.qs c (k - 1) 0 ++ Lb.qs c (k - 1) 1) ∧
    (∀ p, evalWithAnswerFn h (searchM c (.join b n tl tr) k) = some p → agree b p.1.val p.2.val = true ∧ Alone h c tl (k - 1) 0 La p.1 ∧ Alone h c tr (k - 1) 1 Lb p.2) ∧
    ((La = Lz h c tl (k - 1) 0 ((ta h c b tl tr k 0 1 + 1) / 2) ∧ Lb = Lz h c tr (k - 1) 1 (ta h c b tl tr k 0 1 / 2) ∧
        (∃ s, Inv h c tl (k - 1) 0 ((ta h c b tl tr k 0 1 + 1) / 2) s) ∧ (∃ s, Inv h c tr (k - 1) 1 (ta h c b tl tr k 0 1 / 2) s) ∧
        (evalWithAnswerFn h (searchM c (.join b n tl tr) k)).isSome) ∨
      (La = Lx h c tl (k - 1) 0 ∧ Lb = Lx h c tr (k - 1) 1 ∧
        (evalWithAnswerFn h (searchM c (.join b n tl tr) k) = none → prs (agree b) (UV h c tl (k - 1) 0) (UV h c tr (k - 1) 1) = []) ∧
        (WFt (.join b n tl tr) → ¬ Gd h c (.join b n tl tr) k 0))) := by
  have i0 := inv_init h c (.join b n tl tr) k 0
  have e0 : ta h c b tl tr k 0 0 = 0 := tauH_eq _ _ _ (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.zero_le _)
  obtain ⟨_, _, _, _, i0⟩ := i0
  rw [e0] at i0
  obtain ⟨p1, p2⟩ := fill_spec h c (b := b) (next_spec h c tl (k - 1) (2 * 0)) (next_spec h c tr (k - 1) (2 * 0 + 1)) 0 (tl.cap + tr.cap)
    ⟨St.init tl, St.init tr, [], [], []⟩ 0 i0 (fun _ h => absurd h (Nat.not_lt_zero _)) (Nat.le_add_right _ _)
  have l0 : ∀ t k i, (lt (St.init t)).qs c k i = [] := by
    intro t
    induction t with
    | tip r => exact fun _ _ => rfl
    | join b n l r hl hr => intro k i; simp [St.init, lt, Lt.qs, hl, hr]
  simp only [Lt.log_plain h c plain, l0] at p1
  rw [searchM]
  simp only [asked_bind, evalWithAnswerFn_bind]
  simp only [Nat.mul_zero, Nat.zero_add, List.append_nil] at p1 p2
  generalize evalWithAnswerFn h (fillM b (nextM c tl (k - 1) 0) (nextM c tr (k - 1) 1) (tl.cap + tr.cap) ⟨St.init tl, St.init tr, [], [], []⟩) = y at p1 p2 ⊢
  obtain ⟨ok, ⟨l', r', xs', ys', q'⟩⟩ := y
  rcases p2 with ⟨o1, o2, s, f1, f2⟩ | ⟨o1, o2, f1, f2, f3⟩
  · dsimp only at o1 o2 f1 p1 ⊢
    obtain ⟨t1, t2, t3⟩ := fl_ta h c (i := 0) f1 o2 f2
    simp only [Nat.zero_add] at t3
    obtain ⟨p, q', rfl⟩ := List.exists_cons_of_ne_nil o2
    have pm := f1.gq p (List.mem_cons_self ..)
    have hd : (p.1.val, p.2.val) ∈ disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s := by
      have : (p.1.val, p.2.val) ∈ List.drop 0 (disc (agree b) (E h c tl (k - 1) 0) (E h c tr (k - 1) 1) s) := f1.q ▸ List.mem_cons_self ..
      exact this
    refine ⟨Lz h c tl (k - 1) 0 ((s + 1) / 2), Lz h c tr (k - 1) 1 (s / 2), ?_, ?_, .inl ⟨by rw [t3], by rw [t3], ⟨l', by rw [t3]; exact f1.l⟩, ⟨r', by rw [t3]; exact f1.r⟩, rfl⟩⟩
    · have a1 : lt l' = _ := Inv.lt h c f1.l
      have a2 : lt r' = _ := Inv.lt h c f1.r
      rw [← a1, ← a2]
      simpa using p1
    · intro p' hp'
      obtain rfl : p = p' := by simpa using hp'
      exact ⟨(mem_disc _ _ _ _ _ hd).1, Inv.alone h c f1.l (f1.gx _ pm.1), Inv.alone h c f1.r (f1.gy _ pm.2)⟩
  · dsimp only at o1 o2 f1 f2 f3 p1 ⊢
    subst o2
    obtain ⟨a1, a2, a3, a4⟩ := batch_spec h c plain tl (k - 1) 0 l' f1
    obtain ⟨b1, b2, b3, b4⟩ := batch_spec h c plain tr (k - 1) 1 r' f2
    simp only [asked_bind, evalWithAnswerFn_bind, asked_pure, evalWithAnswerFn_pure, List.append_nil]
    refine ⟨Lx h c tl (k - 1) 0, Lx h c tr (k - 1) 1, ?_, ?_, .inr ⟨rfl, rfl, ?_, fun w g => ?_⟩⟩
    · refine List.Perm.trans ?_ (a4.append b4)
      refine (p1.append_right _).trans ?_
      rw [List.perm_iff_count]
      intro a
      simp only [List.count_append]; omega
    · intro p hp
      obtain ⟨m1, m2, m3⟩ := mem_pairs (List.mem_of_head? hp)
      exact ⟨m3, a3 _ m1, b3 _ m2⟩
    · intro hn
      rw [← a2, ← b2, ← map_pairs, List.head?_eq_none_iff.1 hn]; rfl
    · have := f3 w.2.2.1 w.2.2.2.1 w.2.2.2.2 g.1.1 g.1.2 g.2.1 g.2.2.1
      have := g.2.2.2
      have := w.1
      change (D h c b tl tr k 0).length ≤ 0 at *
      omega

end
end ShrincsGolfCandidate.S2769.Signer
