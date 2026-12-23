-- Modified 2026-12-18 by Kasimir. Apply the paired round, carry, leaf and stopped search charges.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentBudGen
import ShrincsGolfCandidate.Match.UnsentBud60Sheet
set_option debug.skipKernelTC true

/-! # Fresh sites in the prefix cache
A site is indexed by the receiving layer. It includes both the parent word
and the entire child search, including the guard calls made by finishers.
-/

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.BudU
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun
  roRun_preserves_fresh zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div)
open scoped BigOperators ENNReal

def cov (l : Nat) (p : HTPos) (q : Query) : Prop := ∃ c a b, c < 2 ^ 24 ∧ q = wireHWots l (htTree l p.nat) (p.leafAt l) c a b

theorem tag_cov {l : Nat} {p : HTPos} {q : Query} (h : cov l p q) : queryTag q = 4 := by
  obtain ⟨c, a, b, -, rfl⟩ := h; exact queryTag_wireHWots _ _ _ _ _ _
theorem pos_lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 992 ∧ p.lf2.val < 512 ∧ p.lf3.val < 412 := ⟨p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt⟩
theorem nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by have := pos_lt p; unfold HTPos.nat; omega
theorem tree_lt (l : Nat) (p : HTPos) : htTree l p.nat < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt ((nat_lt p).trans (by norm_num))
theorem leafAt_lt (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l := by
  interval_cases l
  exacts [p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt]
theorem leafAt_lt' (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < 4096 :=
  (leafAt_lt p hl).trans_le (by interval_cases l <;> decide)

theorem cov_inj {l l' : Nat} {p p' : HTPos} {q : Query} (hl : l < 4) (hl' : l' < 4) (h : cov l p q) (h' : cov l' p' q) :
    l = l' ∧ htTree l p.nat = htTree l' p'.nat ∧ p.leafAt l = p'.leafAt l' := by
  obtain ⟨c, a, b, hc, e⟩ := h
  obtain ⟨c', a', b', hc', e'⟩ := h'
  obtain ⟨h1, h2, h3, -⟩ := wireHWots_inj (by omega) (by omega) (tree_lt l p) (tree_lt l' p') (leafAt_lt' p hl) (leafAt_lt' p' hl') hc hc' (e.symm.trans e')
  exact ⟨h1, h2, h3⟩

/-- Same leaf of layer 3, 2 or 1: same leaves above it too. -/
theorem same_up {l : Nat} (hl : l < 4) {p p' : HTPos} (h1 : htTree l p.nat = htTree l p'.nat) (h2 : p.leafAt l = p'.leafAt l) :
    p.lf3.val = p'.lf3.val ∧ (l < 3 → p.lf2.val = p'.lf2.val) ∧ (l < 2 → p.lf1.val = p'.lf1.val) := by
  have a := pos_lt p
  have b := pos_lt p'
  interval_cases l <;> simp only [htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] at h1 h2 <;> omega

/-- A tree of layer `l` hangs below a leaf of layer `l + 1`. -/
theorem same_tree {l : Nat} (hl : l < 3) {p p' : HTPos} (h : htTree l p.nat = htTree l p'.nat) :
    p.lf3.val = p'.lf3.val ∧ (l < 2 → p.lf2.val = p'.lf2.val) ∧ (l < 1 → p.lf1.val = p'.lf1.val) := by
  have a := pos_lt p
  have b := pos_lt p'
  interval_cases l <;> simp only [htTree, htBitOffset, htHeight, HTPos.nat] at h <;> omega

def key (j : Nat) (p : HTPos) : Nat := if j = 0 then p.nat else htTree (j-1) p.nat
def site (j : Nat) (p : HTPos) (q : Query) : Prop :=
  cov j p q ∨ if j = 0 then FQ p.nat q else TQ (j-1) (key j p) q

theorem site_tag {j : Nat} {p : HTPos} {q : Query} (hj : j < 4) (h : site j p q) :
    queryTag q = 4 ∨ queryTag q = 0 := by
  rcases h with h | h
  · exact .inl (tag_cov h)
  split at h
  · exact .inr (tag_FQ h)
  · exact .inr (tag_TQ (by omega) h)

theorem site_plain {j : Nat} {p : HTPos} {q : Query} (hj : j < 4) (h : site j p q) : ¬ Plain q := by
  rcases h with h | h
  · intro h'; have := h'.1; rw [tag_cov h] at this; omega
  split at h
  · exact not_plain_FQ h
  · exact not_plain_TQ (by omega) h

theorem key_leaf {j : Nat} (hj : j < 4) {p p' : HTPos}
    (h : htTree j p.nat = htTree j p'.nat) (e : p.leafAt j = p'.leafAt j) :
    key j p = key j p' := by
  have a := pos_lt p
  have b := pos_lt p'
  interval_cases j <;> simp [key, htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] at h e ⊢ <;> omega

theorem site_inj {i j : Nat} {p p' : HTPos} {q : Query} (hi : i < 4) (hj : j < 4)
    (a : site i p q) (b : site j p' q) : i = j ∧ key i p = key j p' := by
  rcases a with a | a <;> rcases b with b | b
  · obtain ⟨rfl,h,e⟩ := cov_inj hi hj a b
    exact ⟨rfl,key_leaf hi h e⟩
  · have := tag_cov a
    split at b
    · have := tag_FQ b; omega
    · have := tag_TQ (by omega) b; omega
  · have := tag_cov b
    split at a
    · have := tag_FQ a; omega
    · have := tag_TQ (by omega) a; omega
  · split at a <;> split at b
    · subst i j; exact ⟨rfl,a.2.symm.trans b.2⟩
    · exact (not_TQ_FQ (by omega) b a).elim
    · exact (not_TQ_FQ (by omega) a b).elim
    · have h := a.1; have e := b.1
      exact ⟨by omega,a.2.symm.trans b.2⟩

def Live (c : PrefixCache) (p : HTPos) : Prop := c.banned p = false ∧ c.failed p = false
def Need (c : PrefixCache) (j : Nat) (p : HTPos) : Prop :=
  Live c p ∧ (j = 0 ∨ c.wins.lookup (j-1, key j p) = none)

/-- D comprises all future digest calls. -/
structure Inv (D : Query → Prop) (n : Nat) (c : PrefixCache) (ch : RCache) : Prop where
  msg : ∀ q, D q → ch q = none
  fresh : ∀ j, j < 4 → ∀ p, Need c j p → ∀ q, site j p q → ch q = none
  ban : c.bad3.length + c.bad2.length ≤ n
  stale : c.bad1.length + c.bad0.length ≤ n

variable {D : Query → Prop} {n i : Nat} {c : PrefixCache} {ch : RCache} {p : HTPos}

theorem Inv.mono (h : Inv D n c ch) : Inv D (n+1) c ch :=
  ⟨h.msg,h.fresh,h.ban.trans (Nat.le_succ _),h.stale.trans (Nat.le_succ _)⟩

theorem Inv.pre (h : Inv D n c ch) (hd : ∀ q, D q → queryTag q = 3)
    {α : Type} {a : OracleComp HashSpec α} (ho : OnlyQueries Plain a)
    {x : α × RCache} (hx : x ∈ support (roRun a ch)) : Inv D n c x.2 :=
  ⟨fun q hq => roRun_preserves_fresh ho (fun hp => by have := hp.1; rw [hd q hq] at this; omega) ch (h.msg q hq) x hx,
   fun j hj r hr q hq => roRun_preserves_fresh ho (site_plain hj hq) ch (h.fresh j hj r hr q hq) x hx,
   h.ban, h.stale⟩

def Touch (i : Nat) (p : HTPos) (ch ch' : RCache) : Prop :=
  ∀ q, ¬ site i p q → ch q = none → ch' q = none

theorem Inv.next (h : Inv D n c ch) (hd : ∀ q, D q → queryTag q = 3) (hi : i < 4)
    {ch' : RCache} (ht : Touch i p ch ch') {n' : Nat} {c' : PrefixCache}
    (hb : c'.bad3.length + c'.bad2.length ≤ n') (hs : c'.bad1.length + c'.bad0.length ≤ n')
    (back : ∀ j, j < 4 → ∀ r, Need c' j r → Need c j r ∧ (i = j → key i p ≠ key j r)) :
    Inv D n' c' ch' := by
  refine ⟨fun q hq => ht q (fun a => ?_) (h.msg q hq), fun j hj r hr q hq => ?_,hb,hs⟩
  · have := site_tag hi a; rw [hd q hq] at this; omega
  · obtain ⟨old,diff⟩ := back j hj r hr
    exact ht q (fun a => (site_inj hi hj a hq).elim diff) (h.fresh j hj r old q hq)

def saveWin (c : PrefixCache) (l : Nat) (p : HTPos) (w : Selected) : PrefixCache :=
  {c with wins := ((l,htTree l p.nat), w) :: c.wins}

theorem Inv.win (h : Inv D n c ch) (hd : ∀ q, D q → queryTag q = 3) {l : Nat} (hl : l < 3)
    {ch' : RCache} (ht : Touch (l+1) p ch ch') (w : Selected) :
    Inv D n (saveWin c l p w) ch' := by
  refine h.next hd (by omega) ht h.ban h.stale ?_
  rintro j hj r ⟨hr, hz | miss⟩
  · exact ⟨⟨hr,.inl hz⟩,by omega⟩
  simp only [saveWin, List.lookup_cons] at miss
  split at miss
  · contradiction
  next hne =>
    refine ⟨⟨hr,.inr miss⟩,?_⟩
    rintro rfl e
    exact Bool.eq_false_iff.mp hne (beq_iff_eq.mpr (Prod.ext rfl e.symm))

theorem Inv.mark (h : Inv D n c ch) (hd : ∀ q, D q → queryTag q = 3) (hi : i < 4)
    {ch' : RCache} (ht : Touch i p ch ch') : Inv D (n+1) (c.mark p i) ch' := by
  refine h.next hd hi ht ?_ ?_ ?_
  · have := h.ban; interval_cases i <;> simp [PrefixCache.mark] <;> omega
  · have := h.stale; interval_cases i <;> simp [PrefixCache.mark] <;> omega
  rintro j hj r ⟨hr, miss⟩
  have a := pos_lt p
  have b := pos_lt r
  interval_cases i <;> refine ⟨⟨?_,miss⟩,?_⟩ <;>
    simp [Live, PrefixCache.mark, PrefixCache.banned, PrefixCache.failed] at hr ⊢
  all_goals first | (intro e; subst j; simp [key,htTree,htBitOffset,htHeight,HTPos.nat] at hr ⊢; omega) | grind

theorem strip_lt {l : Nat} (hl : l < 4) (x : Node) : (auth0Strip l x).2 < htCarryT l :=
  Nat.mod_lt _ (by interval_cases l <;> decide)

def upOf (p : HTPos) (l : Nat) (ends : List (List Node)) : Ctx :=
  upCtx (htCtx l (htTree l p.nat) ends) (htHeight l) (l+1) (htTree (l+1) p.nat) (p.leafAt (l+1))

def upF (p : HTPos) (tops : List (Node × Node)) (ds : List Nat) : Ctx :=
  upCtx (ftsCtx p.nat tops ds) (p.uLog+3) 0 (htTree 0 p.nat) (p.leafAt 0)

structure AtSite (i : Nat) (p : HTPos) (ctx : Ctx) : Prop where
  ask : ∀ k j n a b, site i p (ctx.ask k j n a b)
  finish : ∀ k j a, OnlyQueries (site i p) (ctx.finish k j a)

theorem at_ht {l : Nat} (hl : l < 3) (p : HTPos) (ends : List (List Node)) :
    AtSite (l+1) p (upOf p l ends) := by
  refine ⟨?_,fun _ _ _ => onlyQueries_pure _ _⟩
  intro k j n a b
  simp only [upOf, upCtx]
  split
  · exact .inl ⟨0,a,b,by decide,rfl⟩
  · exact .inr (tq_ask (by omega : l < 4) (tree_lt l p) ends k j n a b)

theorem at_fts (p : HTPos) (tops : List (Node × Node)) (ds : List Nat) : AtSite 0 p (upF p tops ds) := by
  refine ⟨?_, fun k j a => onlyQueries_mono (fun _ h => .inr h) (fq_finish (nat_lt p) tops ds k j a)⟩
  intro k j n a b
  simp only [upF, upCtx]
  split
  · exact .inl ⟨0,a,b,by decide,rfl⟩
  · exact .inr (fq_ask (nat_lt p) tops ds k j n a b)

open ShrincsGolfCandidate.S2795.Red (asked) in
def OfferFresh (ctx : Ctx) (ch : RCache) : Prop :=
  (∀ k j n a b, ch (ctx.ask k j n a b) = none) ∧
  ∀ k j a g, ∀ q ∈ asked g (ctx.finish k j a), ch q = none

theorem Inv.offer (h : Inv D n c ch) (hi : i < 4) (hn : Need c i p)
    {ctx : Ctx} (ha : AtSite i p ctx) : OfferFresh ctx ch :=
  ⟨fun _ _ _ _ _ => h.fresh i hi p hn _ (ha.ask ..),
   fun k j a g q hq => h.fresh i hi p hn q (asked_only g _ (ha.finish k j a) q hq)⟩

theorem AtSite.touch {U : WordFn} (ho : OwnU U) {ctx : Ctx} (ha : AtSite i p ctx)
    {A : Judge} {t : Tr} {k : Nat} {x} (hx : x ∈ support (roRun (U ctx A t k) ch)) :
    Touch i p ch x.2 :=
  fun _ hn hq => roRun_preserves_fresh (ho ha.ask ha.finish A t k) hn ch hq x hx

/-- The two conditional laws needed from the memo simulation. -/
structure Laws : Prop where
  ht : ∀ l, l < 3 → ∀ p ends cr, cr < htCarryT (l+1) → ∀ ch, OfferFresh (upOf p l ends) ch →
    RowLaw l (l+1) cr (upOf p l ends) (htShape l) (htHeight l) ch
  fts : ∀ p tops ds, (∀ d, ds.getD d 0 ≤ cap 0 d) → ∀ cr, cr < htCarryT 0 → ∀ ch,
    OfferFresh (upF p tops ds) ch → RowLaw p.uLog 0 cr (upF p tops ds) (ftsShape p.uLog) (p.uLog+3) ch

def JudgeAt (i cr : Nat) := accU (skipOK i) i cr

/-- Stopped moments include the winning reread. -/
structure Tables60 (S : SearchFn) (U : WordFn) : Prop where
  top : ∀ ends ch, (∀ k i n a b, ch ((htCtx 3 0 ends).ask k i n a b) = none) →
    V zSign (S (htCtx 3 0 ends) (htShape 3) (htHeight 3)) ch ≤ qE (Next60.direct 3)
  ht : ∀ l, l < 3 → ∀ p ends cr, cr < htCarryT (l+1) → ∀ ch, OfferFresh (upOf p l ends) ch →
    V zSign (U (upOf p l ends) (JudgeAt (l+1) cr) (htShape l) (htHeight l)) ch ≤
      zSign ^ 1 * qE (Next60.direct l)
  fts : ∀ p tops (ds : List Nat), (∀ d, ds.getD d 0 ≤ cap 0 d) → ∀ cr, cr < htCarryT 0 → ∀ ch,
    (∀ q, site 0 p q → ch q = none) →
    V zSign (U (upF p tops ds) (PairedVerify.choose0 cr) (ftsShape p.uLog) (p.uLog+3)) ch ≤
      zSign ^ 1 * qE (Next60.direct (4+p.sh))

structure SearchCosts60 (S : SearchFn) (U : WordFn) : Prop extends Tables60 S U where
  laws : Laws
  link : LinkS S
  own : OwnU U
  cap : WordCap U
  same : SameFailure U

end ShrincsGolfCandidate.S2769.BudU60
