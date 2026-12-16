-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedPlantUp2

/-! Address separation of first reads from fixed circuit sites and the
public root. The root is one height above the last pair search. -/

namespace ShrincsGolfCandidate.S2769.Red.PkACD
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_hQuery onlyQueries_pure onlyQueries_bind)
open ShrincsGolfCandidate.S2769.BudU (TQ FQ Plain pl_circ tq_HN not_plain_TQ not_plain_FQ adr_circ
  only_fill only_forL tkl dep hdr_toNat hd)
open ShrincsGolfCandidate.S2769.Red.Unsent4 (Inside Belongs tag msg_tag)

theorem queryTag_siteQuery (s : Site) (xs : List Node) : queryTag (siteQuery s xs) = TAG_CIRCUIT := by
  cases s <;> exact queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _

theorem queryTag_root (a b : Node) : queryTag (rootQuery a b) = TAG_CIRCUIT :=
  queryTag_wireCircuit _ (by decide) _ _ _ _ _ _ _

theorem circuit_plain {k l w i j s : Nat} {ns : List Node}
    (h : k = 0 ∨ k = 3 ∧ (2 < j ∨ 0 < l ∧ l < 16) ∧ j < 32 ∨ k = 4 ∨
      k = 5 ∧ (3 < j ∨ 0 < l ∧ l < 16) ∧ j < 32) :
    Plain (wireCircuit 1 (by decide) k l w i j s ns) :=
  (onlyQueries_hQuery _ _).mp (pl_circ h)

theorem site_plain {s : Site} (hs : s.inSearch = false) (xs : List Node) :
    Plain (siteQuery s xs) ∨ ∃ l tr lf n, s = .htLeaf l tr lf n := by
  have hd (r : Fin 15) (d : Fin (roundL r.val)) : d.val < 32 :=
    d.isLt.trans_le ((show ∀ r : Fin 15, roundL r.val ≤ 32 by decide) r)
  cases s with
  | htLeaf => exact .inr ⟨_,_,_,_,rfl⟩
  | htF => exact .inl (circuit_plain (.inl rfl))
  | bgsGuard => exact .inl (circuit_plain (.inr (.inl ⟨rfl,.inr ⟨by decide,by decide⟩,by decide⟩)))
  | bgsMerge => exact .inl (circuit_plain (.inr (.inr (.inl rfl))))
  | bgsEdge p r o d i j =>
    simp [Site.inSearch] at hs
    exact .inl (circuit_plain (.inr (.inl ⟨rfl,by omega,hd r d⟩)))
  | bgsNode p r o d i hn =>
    simp [Site.inSearch] at hs
    exact .inl (circuit_plain (.inr (.inr (.inr ⟨rfl,by omega,hd r d⟩))))

theorem inside_not_plain {t : STree} {q : Query} (h : Inside t q) : ¬ Plain q := by
  cases t with
  | ht l tree => exact not_plain_TQ l.isLt h
  | fts p => exact not_plain_FQ h

theorem callsOf_site {v : CircuitVals} {f : TimeN → BitVec 256} {t : STree}
    {s : Site} (hs : s.inSearch = false) : canonicalQuery v s ∉ callsOf v f t := by
  intro hm
  rcases callsOf_ok hm with h | ⟨w,a,b,_,e⟩
  · rcases site_plain hs ((parents s).map (labelNode v)) with hp | ⟨l,tr,lf,n,rfl⟩
    · exact inside_not_plain h hp
    · have he := Memo.callsOf_fresh hm
      unfold fixedLeaf canonicalQuery at he
      rw [frame_site _ _ (List.length_map _)] at he
      simp [Site.virtual, Site.inSearch, Site.shared] at he
  · exact absurd (((queryTag_siteQuery s _).symm.trans (congrArg queryTag e)).trans
      (msg_tag w a b)) (by decide)

theorem root_inside (a b : Node) : Inside topTree (rootQuery a b) :=
  tq_HN (l := 3) (tree := 0) (by decide) (by decide) 0 8 0 a b

theorem root_header (a b : Node) : tkl (rootQuery a b) = 12800 ∧ dep (rootQuery a b) = 8 :=
  ⟨(adr_circ 1 (by decide) 2 3 0 0 8 0 [a,b]).1,
   (adr_circ 1 (by decide) 2 3 0 0 8 0 [a,b]).2.1⟩

theorem canonical_ne_root (v : CircuitVals) {s : Site} (hs : s.inSearch = false)
    (a b : Node) : canonicalQuery v s ≠ rootQuery a b := by
  intro e
  rcases site_plain hs ((parents s).map (labelNode v)) with hp | ⟨l,tr,lf,n,rfl⟩
  · exact inside_not_plain (e.symm ▸ root_inside a b) hp
  · have he := congrArg tkl e
    unfold canonicalQuery siteQuery Fold.wireFoldLeaf at he
    rw [(adr_circ ..).1, (root_header a b).1] at he
    change 1 % 16 * 2^8 + l.val % 16 * 2^12 = 12800 at he
    omega

theorem rep_header (j : Fin 2) (x : BitVec 256) : tkl (rootRepQuery j x) = 14848 := by
  unfold tkl hd rootRepQuery wireHRep wireRep
  rw [query_word 1 (by decide) _ (by decide : 0 < 8 * 1), if_pos rfl, hdr_toNat]
  change (0 % 256 + (2+8) % 16 * 2^8 + 3 % 16 * 2^12 + 0 % 4096 * 2^16 +
    8 % 32 * 2^28 + j.val % 128 * 2^33 + 0 % 2^24 * 2^40) % 2^16 = 14848
  omega

theorem rep_apart {t : STree} (j : Fin 2) (x : BitVec 256) :
    ¬ Belongs t (rootRepQuery j x) := by
  rintro (h | ⟨w,a,b,_,e⟩)
  · have he := rep_header j x
    cases t with
    | ht => rcases h.1 with h|h <;> omega
    | fts => rcases h.1 with (⟨h,_⟩ | ⟨h,_⟩) | h <;> omega
  · exact absurd (((queryTag_wireHRep 3 0 0 8 j.val x).symm.trans (congrArg queryTag e)).trans
      (msg_tag w a b)) (by decide)

theorem rootRep_ne_site (s : Site) (xs : List Node) (j : Fin 2) (x : BitVec 256) :
    siteQuery s xs ≠ rootRepQuery j x := by
  cases s <;> exact wireCircuit_ne_wireRep (b := 1) (hb := le_rfl) (by decide) (by decide)

theorem rootRep_ne_root (a b : Node) (j : Fin 2) (x : BitVec 256) :
    rootQuery a b ≠ rootRepQuery j x := fun e => rep_apart (t := topTree) j x
      (e ▸ Or.inl (root_inside a b))


section
variable (c : Ctx) (q : Query)
  (eq : ∀ k, k < 9 → ∀ i n a b, c.ask k i n a b ≠ q)
  (fin : ∀ k i a, OnlyQueries (· ≠ q) (c.finish k i a))

include eq in
theorem lower_add {k : Nat} (hk : k < 9) (i : Nat) :
    ∀ ps m, OnlyQueries (· ≠ q) (addM c k i ps m)
  | [], _ => onlyQueries_pure _ _
  | p :: ps, m => by
    rw [addM]; split
    · exact lower_add hk i ps m
    · exact onlyQueries_bind ((onlyQueries_hQuery (· ≠ q) _).mpr (eq k hk _ _ _ _)) fun _ =>
        lower_add hk i ps _

include eq in
theorem lower_batch : ∀ t k i s, k < 9 → OnlyQueries (· ≠ q) (batchM c t k i s) := by
  intro t
  induction t with
  | tip r =>
    intro k i s hk
    cases s with
    | tip =>
      exact onlyQueries_bind (only_forL (fun _ => onlyQueries_bind
        ((onlyQueries_hQuery (· ≠ q) _).mpr (eq k hk _ _ _ _)) fun _ => onlyQueries_pure _ _) _) fun _ =>
        onlyQueries_pure _ _
    | join => exact onlyQueries_pure _ _
  | join b n tl tr il ir =>
    intro k i s hk
    cases s with
    | tip => exact onlyQueries_pure _ _
    | join =>
      have hk' : k-1 < 9 := by omega
      exact onlyQueries_bind (il _ _ _ hk') fun _ => onlyQueries_bind (ir _ _ _ hk') fun _ =>
        onlyQueries_bind (lower_add c q eq hk _ _ _) fun _ => onlyQueries_pure _ _

include eq fin in
theorem lower_next : ∀ t k i s, k < 9 → OnlyQueries (· ≠ q) (nextM c t k i s) := by
  intro t
  induction t with
  | tip r =>
    intro k i s hk
    cases s with
    | tip =>
      rw [nextM]; split
      · exact onlyQueries_bind ((onlyQueries_hQuery (· ≠ q) _).mpr (eq k hk _ _ _ _)) fun a =>
          onlyQueries_bind (fin _ _ a) fun _ => onlyQueries_pure _ _
      · exact onlyQueries_pure _ _
    | join => exact onlyQueries_pure _ _
  | join b n tl tr il ir =>
    intro k i s hk
    cases s with
    | tip => exact onlyQueries_pure _ _
    | join =>
      rw [nextM]; split
      · have hk' : k-1 < 9 := by omega
        refine onlyQueries_bind (only_fill (fun s => il _ _ s hk') (fun s => ir _ _ s hk') _ _) ?_
        rintro ⟨ok,H⟩
        dsimp only
        split
        · exact onlyQueries_bind ((onlyQueries_hQuery (· ≠ q) _).mpr (eq k hk _ _ _ _)) fun a =>
            onlyQueries_bind (fin _ _ a) fun _ => onlyQueries_pure _ _
        · exact onlyQueries_pure _ _
      · exact onlyQueries_pure _ _

include eq fin in
theorem lower_search (t : Tr) : OnlyQueries (· ≠ q) (searchM c t 9) := by
  cases t with
  | tip => exact onlyQueries_pure _ _
  | join b n l r =>
    have hn := lower_next c q eq fin
    have hb := lower_batch c q eq
    have hk : 9-1 < 9 := by decide
    refine onlyQueries_bind (only_fill (fun s => hn l _ _ s hk) (fun s => hn r _ _ s hk) _ _) ?_
    rintro ⟨ok,H⟩
    dsimp only
    split
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind (hb l _ _ _ hk) fun _ => onlyQueries_bind (hb r _ _ _ hk) fun _ =>
        onlyQueries_pure _ _
end

theorem top_ask (ends : List (List Node)) (a b : Node) (k : Nat) (hk : k < 9)
    (i n : Nat) (x y : Node) : (htCtx 3 0 ends).ask k i n x y ≠ rootQuery a b := by
  intro e
  have he := (congrArg dep e).trans (root_header a b).2
  simp only [htCtx] at he
  split at he
  · unfold Fold.wireFoldLeaf at he
    rw [(adr_circ ..).2.1] at he; contradiction
  · unfold wireHN at he
    rw [(adr_circ ..).2.1] at he; omega

theorem callsOf_root {v : CircuitVals} {f : TimeN → BitVec 256} {t : STree} (a b : Node) :
    rootQuery a b ∉ callsOf v f t := by
  intro he
  have ht := belongs_inj (callsOf_ok he) (t' := topTree) (.inl (root_inside a b))
  subst t
  have hs : OnlyQueries (· ≠ rootQuery a b) (treeProg v topTree) := by
    rw [treeProg, up_top]
    simp only [srchM, topTree, ctxOf, STree.shape, STree.height, show (3 : Fin 4).val = 3 from rfl,
      show htHeight 3 = 9 from rfl]
    generalize htShape 3 = t3
    exact lower_search (htCtx 3 0 (leafVals v 3 ⟨0, by decide⟩)) (rootQuery a b) (top_ask _ a b)
      (fun _ _ _ => onlyQueries_pure _ _) t3
  exact Memo.domain (fixedLeaf v) (stream f) hs [] (by simp) _ he rfl

end ShrincsGolfCandidate.S2769.Red.PkACD
