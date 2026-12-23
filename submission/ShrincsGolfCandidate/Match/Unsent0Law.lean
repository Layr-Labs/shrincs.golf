-- Modified 2026-12-18 by Kasimir. Apply the same list and refusal bounds to the paired HT0 predicate.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentLeak3
import ShrincsGolfCandidate.Match.RedPkI1
import ShrincsGolfCandidate.Match.UnsentFail
set_option debug.skipKernelTC true

/-! Initial freshness for a complete offer search. A guard may be read
several times, including in the computation of a losing candidate. -/
namespace ShrincsGolfCandidate.S2769

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun)
open ShrincsGolfCandidate.S2795.Red (asked asked_bind asked_hQuery)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Scheme Red
open scoped ENNReal

namespace Red.Memo

def Clear (ch : RCache) {α : Type} (p : OracleComp HashSpec α) : Prop :=
  ∀ h, ∀ q ∈ asked h p, ch q = none

variable {ch : RCache} {c : Ctx}

theorem clear_pure {α : Type} (v : α) : Clear ch (pure v : OracleComp HashSpec α) :=
  fun _ _ h => nomatch h

theorem clear_bind {α β : Type} {p : OracleComp HashSpec α} {g : α → OracleComp HashSpec β}
    (hp : Clear ch p) (hg : ∀ x, Clear ch (g x)) : Clear ch (p >>= g) := by
  intro h q hq
  rw [asked_bind, List.mem_append] at hq
  exact hq.elim (hp h q) (hg _ h q)

theorem clear_ask (hf : CapU.OfferFresh c ch) (k i n a b) :
    Clear ch (hQuery (c.ask k i n a b)) := by
  intro h q hq
  rw [asked_hQuery, List.mem_singleton] at hq
  rw [hq]
  exact hf.1 _ _ _ _ _

theorem clear_fill {b : Nat} {nl nr : St → OracleComp HashSpec (Option VT × St)}
    (hl : ∀ s, Clear ch (nl s)) (hr : ∀ s, Clear ch (nr s)) :
    ∀ n H, Clear ch (fillM b nl nr n H)
  | 0, _ => clear_pure _
  | n+1, _ => by
    unfold fillM
    split_ifs
    · exact clear_pure _
    · refine clear_bind (hl _) ?_
      rintro ⟨_ | x, l⟩
      exacts [clear_pure _, clear_fill hl hr n _]
    · refine clear_bind (hr _) ?_
      rintro ⟨_ | y, r⟩
      exacts [clear_pure _, clear_fill hl hr n _]

theorem clear_next (hf : CapU.OfferFresh c ch) :
    ∀ t k i s, Clear ch (nextM c t k i s)
  | .tip r, k, i, .tip seen => by
    unfold nextM
    split
    · exact clear_bind (clear_ask hf _ _ _ _ _) fun a =>
        clear_bind (hf.2 k i a) fun _ => clear_pure _
    · exact clear_pure _
  | .join b n l r, k, i, .join .. => by
    unfold nextM
    split
    · refine clear_bind (clear_fill (clear_next hf l _ _) (clear_next hf r _ _) _ _) ?_
      rintro ⟨ok,H⟩
      dsimp only
      split
      · exact clear_bind (clear_ask hf _ _ _ _ _) fun a =>
          clear_bind (hf.2 k i a) fun _ => clear_pure _
      · exact clear_pure _
    · exact clear_pure _
  | .tip _, _, _, .join .. => by unfold nextM; exact clear_pure _
  | .join .., _, _, .tip _ => by unfold nextM; exact clear_pure _

theorem clear_try (hf : CapU.OfferFresh c ch) (A : Judge) (b : Nat) (l r : Tr) (k : Nat) :
    ∀ n j H, Clear ch (tryM c A restU b l r k n j H)
  | 0, _, _ => clear_pure _
  | n+1, j, H => by
    unfold tryM
    refine clear_bind (clear_fill (clear_next hf l _ _) (clear_next hf r _ _) _ _) fun x => ?_
    split
    · exact clear_pure _
    · refine clear_bind (clear_ask hf _ _ _ _ _) fun a => ?_
      split_ifs
      exacts [clear_pure _, clear_pure _, clear_try hf A b l r k n _ _]

theorem clear_full (hf : CapU.OfferFresh c ch) (A : Judge) (t : Tr) (k : Nat) :
    Clear ch (fullU c A t k) := by
  cases t with
  | tip => exact clear_pure _
  | join => exact clear_try hf A _ _ _ k _ _ _

theorem full_event (hf : CapU.OfferFresh c ch) (A : Judge) (t : Tr) (k : Nat)
    (w : Nat → Nat) (hc : Bud.One c) (hw : ∀ h, Bud.Weigh h c w)
    (ht : t.cap + t.lazyHard w k ≤ TIMES) (E : Option (VT × VT) → Prop) :
    Pr[fun x => E x.1 | roRun (fullU c A t k) ch] =
    Pr[fun f => E (run (∅ : RCache) (stream f) (fullU c A t k) []).out | $ᵗ (TimeN → Raw)] :=
  fresh_event _ _ (fun h _ => by
    rw [zero_add]
    exact (Signer.fullU_calls h c A w hc (hw h) t k).trans ht) (clear_full hf A t k) E

end Red.Memo

/-- An empty-cache memo bound suffices for every initially fresh cache.
No freshness test is applied to reads made during the search itself. -/
theorem offer_law_iff {l cr k : Nat} {t : Tr} {c : Ctx} {ch : RCache}
    (hf : CapU.OfferFresh c ch) (w : Nat → Nat) (hc : Bud.One c)
    (hw : ∀ h, Bud.Weigh h c w) (ht : t.cap + t.lazyHard w k ≤ TIMES) :
    CapU.OfferLaw l cr c t k ch ↔ CapU.OfferLaw l cr c t k ∅ := by
  have he : CapU.OfferFresh c ∅ := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  let A := accU (skipOK l) l cr
  unfold CapU.OfferLaw
  rw [Memo.full_event hf A t k w hc hw ht (· = none),
    Memo.full_event he A t k w hc hw ht (· = none)]

theorem ht_offer_law_iff (l tree : Nat) (hl : l < 3)
    (ends : List (List Node)) (parent lf cr : Nat) (ch : RCache) :
    let c := upCtx (htCtx l tree ends) (htHeight l) (l+1) parent lf
    CapU.OfferFresh c ch →
    (CapU.OfferLaw (l+1) cr c (htShape l) (htHeight l) ch ↔
      CapU.OfferLaw (l+1) cr c (htShape l) (htHeight l) ∅) := by
  intro c hf
  exact offer_law_iff hf (fun _ => 1) (Bud.one_up (Bud.one_ht _ _ _) _ _ _ _)
    (fun h => Bud.weigh_ht h l tree ends) (Memo.room (.ht ⟨l, by omega⟩ ⟨0, by positivity⟩))

theorem fts_offer_law_iff (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7)
    (tops : List (Node × Node)) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ cap 0 d)
    (parent lf cr : Nat) (ch : RCache) :
    let c := upCtx (ftsCtx pos tops ds) (u+3) 0 parent lf
    CapU.OfferFresh c ch →
    (CapU.OfferLaw 0 cr c (ftsShape u) (u+3) ch ↔
      CapU.OfferLaw 0 cr c (ftsShape u) (u+3) ∅) := by
  intro c hf
  refine offer_law_iff hf ftsWeight (Bud.one_up (Bud.one_fts _ _ _) _ _ _ _)
    (fun h => Bud.weigh_fts h pos tops ds hd) ?_
  interval_cases u <;> decide +kernel

theorem paired_offer_law_iff {cr k : Nat} {t : Tr} {c : Ctx} {ch : RCache}
    (hf : CapU.OfferFresh c ch) (w : Nat → Nat) (hc : Bud.One c)
    (hw : ∀ h, Bud.Weigh h c w) (ht : t.cap + t.lazyHard w k ≤ TIMES) :
    CapU.pairedOfferLaw cr c t k ch ↔ CapU.pairedOfferLaw cr c t k ∅ := by
  have he : CapU.OfferFresh c ∅ := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  let A := PairedVerify.choose0 cr
  unfold CapU.pairedOfferLaw
  rw [Memo.full_event hf A t k w hc hw ht (· = none),
    Memo.full_event he A t k w hc hw ht (· = none)]

theorem fts_paired_offer_law_iff (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7)
    (tops : List (Node × Node)) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ cap 0 d)
    (parent lf cr : Nat) (ch : RCache) :
    let c := upCtx (ftsCtx pos tops ds) (u+3) 0 parent lf
    CapU.OfferFresh c ch →
    (CapU.pairedOfferLaw cr c (ftsShape u) (u+3) ch ↔
      CapU.pairedOfferLaw cr c (ftsShape u) (u+3) ∅) := by
  intro c hf
  refine paired_offer_law_iff hf ftsWeight (Bud.one_up (Bud.one_fts _ _ _) _ _ _ _)
    (fun h => Bud.weigh_fts h pos tops ds hd) ?_
  interval_cases u <;> decide +kernel

end ShrincsGolfCandidate.S2769

namespace ShrincsGolfCandidate.S2769.Red.Offer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun footprint)
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open scoped ENNReal

noncomputable section

/-- A finite domain for the proof by eager sampling. -/
def domain {α : Type} (p : OracleComp HashSpec α) : Finset Query :=
  footprint p ∪ Finset.univ.image (fun x : Bytes 64 => (⟨0,x⟩ : Query))

theorem domain_one {α : Type} (p : OracleComp HashSpec α) {q : Query} (h : q.blocks = 1) :
    q ∈ domain p := by
  obtain ⟨j,x⟩ := q
  have hj : j = 0 := Nat.succ.inj h
  subst j
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

def bank (c : Ctx) (t : Tr) (K : Nat) (extra : Nat → Query → Prop) (j : Nat) (q : Query) : Prop :=
  (∃ i n a b, At t K 0 j i n ∧ q = c.ask j i n a b) ∨ extra j q

variable {Q : Finset Query} {c : Ctx} {t : Tr} {K : Nat} {extra : Nat → Query → Prop}

theorem bank_hosts : Hosts c (bank c t K extra) t K 0 :=
  fun {_j i n} a x y => .inl ⟨i,n,x,y,a,rfl⟩

theorem bank_sep (hc : AskInjAt c t K 0)
    (hex : ∀ {k j q}, extra k q → extra j q → k = j)
    (hne : ∀ {k i j q}, RawAt c k i q → ¬ extra j q)
    {k j q} (a : bank c t K extra k q) (b : bank c t K extra j q) : k = j := by
  rcases a with ⟨x,n,u,v,h,rfl⟩ | a <;> rcases b with ⟨y,m,w,z,g,e⟩ | b
  · exact (hc _ _ _ _ _ _ _ _ _ _ h g e).1
  · exact False.elim (hne (i := x) (k := k) ⟨n,u,v,rfl⟩ b)
  · exact False.elim (hne (i := y) (k := j) ⟨m,w,z,e⟩ a)
  · exact hex a b

theorem bank_mem (ho : Bud.One c) (hex : ∀ {k q}, extra k q → q.blocks = 1)
    (hQ : ∀ {q}, q.blocks = 1 → q ∈ Q) {k q} (hq : bank c t K extra k q) : q ∈ Q := by
  apply hQ
  rcases hq with ⟨i,n,a,b,_,rfl⟩ | h
  · exact ho ..
  · exact hex h

theorem merkle_twin {q r : Query} (hq : q ∈ Q) (hr : r ∈ Q) (hne : q ≠ r) :
    Match.pr (fun g : Table Q => merkleNodeOf (read g q) = merkleNodeOf (read g r)) ≤ 4 / 2^126 :=
  (collision merkleNodeOf (by positivity) share_merkle hq hr hne).trans (by norm_num)

theorem plain_widths (hc : Plain c) : ∀ t k, Widths c t k
  | .tip _, _ => trivial
  | .join _ _ l r, k => ⟨.inr (fun h i q => congrArg Prod.fst (finish_plain h c hc (k-1) i q)),
      plain_widths hc l _, plain_widths hc r _⟩

theorem plain_stages (hp : Plain c) (ho : Bud.One c) (hc : AskInjAt c t K 0)
    (hQ : ∀ {q}, q.blocks = 1 → q ∈ Q) :
    Stages Q c (bank c t K fun _ _ => False) := by
  have mem := @bank_mem Q c t K (fun _ _ => False) ho (fun h => h.elim) hQ
  refine ⟨bank_sep hc (fun h => h.elim) (fun _ h => h.elim), @mem, ?_, ?_⟩
  · intro j i q h h' _ hq he
    rw [value, value, finish_plain h c hp, finish_plain h' c hp, he q hq]
  · intro j i q r _ _ hq hr hn
    simp only [value, finish_plain _ _ hp]
    exact merkle_twin (mem hq) (mem hr) hn

/-- A search join reading guarded entries has modulus one. -/
def narrow : Tr → Nat → Bool
  | .tip _, _ => true
  | .join b _ l r, k => decide (b = 1 ∨ 3 ≤ k-1) && narrow l (k-1) && narrow r (k-1)

theorem narrow_fts : ∀ u < 7, 4 ≤ u → narrow (ftsShape u) (u+3) = true := by decide +kernel

variable {pos u p lf : Nat} {tops : List (Node × Node)} {ds : List Nat}

theorem fts_widths : ∀ {t j}, narrow t j = true →
    Widths (upCtx (ftsCtx pos tops ds) K u p lf) t j
  | .tip _, _, _ => trivial
  | .join _ _ _ _, _, e => by
    simp only [narrow, Bool.and_eq_true, decide_eq_true_eq] at e
    exact ⟨e.1.1.imp_right (fun h => fts_high h), fts_widths e.1.2, fts_widths e.2⟩

theorem aux_sep {j k : Nat} {q : Query} (h : aux pos j q) (h' : aux pos k q) : j = k := by
  obtain ⟨hj,_,_,_,hs,rfl⟩ := h
  obtain ⟨hk,_,_,_,hs',e⟩ := h'
  exact (edge_inj hj hk hs hs' e).1

theorem aux_one {k : Nat} {q : Query} (h : aux pos k q) : q.blocks = 1 := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h; rfl

theorem fts_stages (hd : ∀ d, ds.getD d 0 ≤ cap 0 d)
    (hc : AskInjAt (upCtx (ftsCtx pos tops ds) K u p lf) t K 0)
    (hQ : ∀ {q}, q.blocks = 1 → q ∈ Q) :
    let ctx := upCtx (ftsCtx pos tops ds) K u p lf
    Stages Q ctx (bank ctx t K (aux pos)) := by
  intro ctx
  have mem := @bank_mem Q ctx t K (aux pos) (Bud.one_up (Bud.one_fts pos tops ds) _ _ _ _) aux_one hQ
  refine ⟨bank_sep (extra := aux pos) hc (fun a b => aux_sep a b) (fun {k i j q} ha => raw_not_edge (q := j) (a := q) ha), @mem, ?_, ?_⟩
  · intro k i q h h' _ hq he
    by_cases hk : k < 3
    · rw [fts_low hd hk, fts_low hd hk]
      refine atStep_eq (he q hq) fun s hs x => he _ (.inr ⟨hk,i,s,x,hs.trans_le (chain_length hk),rfl⟩)
    · rw [fts_high (by omega), fts_high (by omega), he q hq]
  · intro k i q r hq hr hq' hr' hn
    by_cases hk : k < 3
    · simp only [ctx, fts_low hd hk]
      refine (guard_twin hk (fun _ a => hQ (aux_one a)) (raw_not_edge hq) (raw_not_edge hr)
        (mem hq') (mem hr') hn _ (chain_length hk)).trans ?_
      have h : (cap 0 (2-k) : ℝ) ≤ 8 := by exact_mod_cast chain_length hk
      linarith
    · simp only [ctx, fts_high (le_of_not_gt hk)]
      exact merkle_twin (mem hq') (mem hr') hn

theorem by_shape {l cr : Nat} (hl : l < 4) (hcr : cr < htCarryT l)
    (hc : AskInjAt c t K 0) (hf : Fits t K) (hw : WFt t) (hb : Match2769.Offers.valid t = true) (hd : Widths c t K)
    (hn : 0 < t.hard)
    (hs : ∀ {Q : Finset Query}, (∀ {q : Query}, q.blocks = 1 → q ∈ Q) →
      Stages Q c (bank c t K extra)) : CapU.OfferLaw l cr c t K ∅ := by
  cases t with
  | tip => exact absurd hn (lt_irrefl _)
  | join b n x y =>
    let prog := fullU c (accU (skipOK l) l cr) (.join b n x y) K
    exact table_law hl hcr (hs (domain_one prog)) bank_hosts hc hf hw hb hd Finset.subset_union_left

theorem paired_by_shape {cr : Nat} (hcr : cr < htCarryT 0)
    (hc : AskInjAt c t K 0) (hf : Fits t K) (hw : WFt t) (hb : Match2769.Offers.valid t = true) (hd : Widths c t K)
    (hn : 0 < t.hard)
    (hs : ∀ {Q : Finset Query}, (∀ {q : Query}, q.blocks = 1 → q ∈ Q) →
      Stages Q c (bank c t K extra)) : CapU.pairedOfferLaw cr c t K ∅ := by
  cases t with
  | tip => exact absurd hn (lt_irrefl _)
  | join b n x y =>
    let prog := fullU c (PairedVerify.choose0 cr) (.join b n x y) K
    exact paired_table_law hcr (hs (domain_one prog)) bank_hosts hc hf hw hb hd Finset.subset_union_left

end
end ShrincsGolfCandidate.S2769.Red.Offer

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf Scheme Signer Red.Offer
open ShrincsGolfCandidate.S2795.Budgets (RCache)

/-- All leaf outputs, for all nonces, are sampled together with the other
search keys. The absorbing ends may already have been fixed. -/
theorem ht_offer_law (l tree : Nat) (hl : l < 3) (ht : tree < 2^64)
    (ends : List (List Node)) (parent lf cr : Nat) (hcr : cr < htCarryT (l+1))
    (ch : RCache) :
    let c := upCtx (htCtx l tree ends) (htHeight l) (l+1) parent lf
    CapU.OfferFresh c ch →
    CapU.OfferLaw (l+1) cr c (htShape l) (htHeight l) ch := by
  intro c hf
  apply (ht_offer_law_iff l tree hl ends parent lf cr ch hf).mpr
  obtain ⟨hok,hn⟩ := ok_ht l (by omega)
  obtain ⟨hin,hfit⟩ := ask_ht l tree (by omega) ht ends
  obtain ⟨_,hw,hb,hr⟩ := okb_sound hok
  have hi : AskInjAt c (htShape l) (htHeight l) 0 := by
    refine inj_up (ht_tag _ _ _) hin ?_ _ _ _
    intro i n ha
    have e := (ha.anc hfit).2
    exact ⟨by simpa using e, (hr _ _ _ _ ha).2.2 (by unfold htHeight; split <;> decide)⟩
  have hp : Plain c := Bud.plain_ht l tree ends
  exact by_shape (extra := fun _ _ => False) (by omega) hcr hi hfit hw hb (plain_widths hp _ _) hn
    (fun hQ => plain_stages hp (Bud.one_up (Bud.one_ht _ _ _) _ _ _ _) hi hQ)

/-- The guard suffixes may be shared. Only the initial cache is tested. -/
theorem fts_offer_law (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7)
    (tops : List (Node × Node)) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ cap 0 d)
    (parent lf cr : Nat) (hcr : cr < htCarryT 0) (ch : RCache) :
    let c := upCtx (ftsCtx pos tops ds) (u+3) 0 parent lf
    CapU.OfferFresh c ch → CapU.OfferLaw 0 cr c (ftsShape u) (u+3) ch := by
  intro c hf
  apply (fts_offer_law_iff pos u h4 h7 tops ds hd parent lf cr ch hf).mpr
  obtain ⟨hok,hn⟩ := ok_fts u h7 h4
  obtain ⟨hin,hfit⟩ := ask_fts pos u h4 h7 tops ds
  obtain ⟨_,hw,hb,hr⟩ := okb_sound hok
  have hi : AskInjAt c (ftsShape u) (u+3) 0 := by
    refine inj_up (fts_tag _ _ _) hin ?_ _ _ _
    intro i n ha
    have e := (ha.anc hfit).2
    exact ⟨by simpa using e, (hr _ _ _ _ ha).2.2 (by omega)⟩
  exact by_shape (extra := aux pos) (by decide) hcr hi hfit hw hb (fts_widths (narrow_fts u h7 h4)) hn
    (fun hQ => fts_stages hd hi hQ)

theorem fts_paired_offer_law (pos u : Nat) (h4 : 4 ≤ u) (h7 : u < 7)
    (tops : List (Node × Node)) (ds : List Nat) (hd : ∀ d, ds.getD d 0 ≤ cap 0 d)
    (parent lf cr : Nat) (hcr : cr < htCarryT 0) (ch : RCache) :
    let c := upCtx (ftsCtx pos tops ds) (u+3) 0 parent lf
    CapU.OfferFresh c ch → CapU.pairedOfferLaw cr c (ftsShape u) (u+3) ch := by
  intro c hf
  apply (fts_paired_offer_law_iff pos u h4 h7 tops ds hd parent lf cr ch hf).mpr
  obtain ⟨hok,hn⟩ := ok_fts u h7 h4
  obtain ⟨hin,hfit⟩ := ask_fts pos u h4 h7 tops ds
  obtain ⟨_,hw,hb,hr⟩ := okb_sound hok
  have hi : AskInjAt c (ftsShape u) (u+3) 0 := by
    refine inj_up (fts_tag _ _ _) hin ?_ _ _ _
    intro i n ha
    have e := (ha.anc hfit).2
    exact ⟨by simpa using e, (hr _ _ _ _ ha).2.2 (by omega)⟩
  exact paired_by_shape (extra := aux pos) hcr hi hfit hw hb (fts_widths (narrow_fts u h7 h4)) hn
    (fun hQ => fts_stages hd hi hQ)

end ShrincsGolfCandidate.S2769

namespace ShrincsGolfCandidate.S2769

theorem emptyOffers : CapU.EmptyOffers where
  ht l tree hl ht ends parent lf cr hc :=
    ht_offer_law l tree hl ht ends parent lf cr hc ∅ ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  fts pos u h4 h7 tops ds hd parent lf cr hc :=
    fts_offer_law pos u h4 h7 tops ds hd parent lf cr hc ∅
      ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end ShrincsGolfCandidate.S2769
