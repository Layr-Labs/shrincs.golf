import ShrincsGolfCandidate.S2795.RedOverGen
import ShrincsGolfCandidate.S2795.RedOverWots
import ShrincsGolfCandidate.S2795.RedBias
import ShrincsGolfCandidate.S2795.RedCircuitFts

/-!
# The planted hash function (`RedOver.lean`)

`HTab` holds one 256-bit answer for every call that the honest signer may make: PRF calls, salt calls, first and last calls of all sites, and
counter calls. `planted sk t base` answers these calls from `t` and every other query from `base`.

* A doubled node has two answers, `mid s` at the node's query and `last s` at the second call, which hashes `mid s`.
* The table of counter answers is for carry 0; the planted answer is shifted to the carry of the leaf's lowest path node (`shiftAns`).
  Only the counters that the signer asks for are planted (`Reads`), so later counters stay fresh.
* `H_msg` is not planted.

`planted_*` say what each kind of query returns, and `eval_search_planted` that the signer's search depends on the counter table alone.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-! ### Table -/

abbrev CtrN : Type := Fin (2 ^ 24)
def ctrN (c : Nat) : CtrN := ⟨c % 2 ^ 24, Nat.mod_lt _ (by decide)⟩

/-- Honest calls. -/
inductive HKey where
  | prf (c : PrfCall)
  | msg (m : Message)
  /-- First call of a doubled node. -/
  | mid (s : Site)
  /-- Last call of a site. -/
  | last (s : Site)
  | wots (w : WotsLeaf) (c : CtrN)

abbrev HTab : Type := HKey → BitVec 256

/-- Guard chain starts and group coefficients from all PRF answers. -/
def prfPlant (pa : PrfCall → BitVec 256) : (GuardSeed → BitVec 128) × CoefTab :=
  (fun g => (pa (.guard g.pos g.owner ⟨g.leaf.val / 2, by omega⟩)).extractLsb' (128 * (g.leaf.val % 2)) 128, (prfCoefs pa).2)

def valsOf (x : (GuardSeed → BitVec 128) × CoefTab) (av mv : Site → BitVec 256) : CircuitVals :=
  ⟨x.1, fun c => feNode (startF (x.2 c.grp) c.pt), av, fun y => mv y.1⟩

def HTab.vals (t : HTab) : CircuitVals := valsOf (prfPlant fun c => t (.prf c)) (fun s => t (.last s)) fun s => t (.mid s)

/-- Counter answers of leaf `w`, for carry 0. -/
def HTab.raw (t : HTab) (w : WotsLeaf) (c : Nat) : BitVec 256 := t (.wots w (ctrN c))

/-- The signer's decoder at carry 0. -/
abbrev dec0 (l : Nat) : BitVec 256 → Option (List Nat) := decodeHWotsTarget l 0

/-- The signer asks for counter `c` of a leaf of layer `l` with counter answers `f`. -/
def Reads (l : Nat) (f : Nat → BitVec 256) (c : Nat) : Prop := c < htMaxCtr l ∧ ReadsFrom (dec0 l) (skipOK l) f c 0 SKIP_K

/-- Result of the search: counter and word, or `none` if the leaf fails. -/
def searchRaw (l : Nat) (f : Nat → BitVec 256) : Option (Nat × List Nat) := searchV (dec0 l) (skipOK l) f (htMaxCtr l) 0 SKIP_K

theorem htMaxCtr_le24 : ∀ l < 4, htMaxCtr l ≤ 2 ^ 24 := by decide

/-! ### Places -/

open Classical in
noncomputable def keyLoc (sk : SecretKey) (t : HTab) : HKey → Option Query
  | .prf c => some (prfQuery (skSeedOf sk) c)
  | .msg m => some (wirePrfMsg (skPrfOf sk) m)
  | .mid s => if siteExtra s = 0 then none else some (canonicalQuery t.vals s)
  | .last s => some (if siteExtra s = 0 then canonicalQuery t.vals s else siteRepQuery s 0 (t (.mid s)))
  | .wots w c => if Reads w.l.val (t.raw w) c.val then some (wotsQuery w c.val (msgPair t.vals w).1 (msgPair t.vals w).2) else none

noncomputable def keyEnc (t : HTab) : HKey → BitVec 256 ≃ BitVec 256
  | .wots w _ => shiftAns w.l (auth0CarryOf t.vals w)
  | _ => Equiv.refl _

def keyRk : HKey → Nat
  | .prf _ | .msg _ => 0
  | .mid s => 2 * labelDepth (.inr s) + 1
  | .last s => 2 * labelDepth (.inr s) + 2
  | .wots _ c => 10000 + c.val

theorem labelDepth_le (s : Site) : labelDepth (.inr s) ≤ 2000 := by
  cases s with
  | bgsGuard _ _ _ st => have := st.isLt; simp only [labelDepth]; omega
  | bgsMerge _ r _ _ => simp only [labelDepth]; omega
  | bgsEdge _ r _ d _ st => have := st.isLt; have := cap_le r.isLt d.isLt; simp only [labelDepth]; omega
  | bgsNode => simp only [labelDepth]; omega
  | bgsMerkle pos h _ => have := h.isLt; have := posULog_le pos.val; simp only [labelDepth]; omega
  | htF l _ _ _ st => have := st.isLt; have := htW_bounds l.val; simp only [labelDepth]; omega
  | htLeaf => simp only [labelDepth]; omega
  | htH l _ h _ => have := h.isLt; have := htHeight_cases l.val; simp only [labelDepth]; omega

section
variable {t t' : HTab}

theorem labelNode_congr (hp : ∀ c, t (.prf c) = t' (.prf c)) : ∀ u : Label, (∀ s, u = .inr s → t (.last s) = t' (.last s)) →
    labelNode t.vals u = labelNode t'.vals u := by
  have e : (fun c => t (.prf c)) = fun c => t' (.prf c) := funext hp
  rintro ((g | c) | s) h
  · change seedNode ((prfPlant fun c => t (.prf c)).1 g) = seedNode ((prfPlant fun c => t' (.prf c)).1 g); rw [e]
  · change feNode (startF ((prfPlant fun c => t (.prf c)).2 c.grp) c.pt) = feNode (startF ((prfPlant fun c => t' (.prf c)).2 c.grp) c.pt); rw [e]
  · exact congrArg (siteRed s) (h s rfl)

variable {k : HKey} (h : ∀ j, keyRk j < keyRk k → t j = t' j)
include h

private theorem query_dep {s : Site} (hs : 2 * labelDepth (.inr s) < keyRk k) : canonicalQuery t.vals s = canonicalQuery t'.vals s := by
  unfold canonicalQuery
  congr 1
  refine List.map_congr_left fun u hu => labelNode_congr (fun c => h _ (lt_of_le_of_lt (Nat.zero_le _) hs)) u fun s' e => h _ ?_
  subst e
  have := labelDepth_parent_lt s hu
  change 2 * labelDepth (.inr s') + 2 < _; omega

private theorem node_dep (hk : 10000 ≤ keyRk k) (s : Site) : labelNode t.vals (.inr s) = labelNode t'.vals (.inr s) := by
  refine congrArg (siteRed s) (h (.last s) ?_)
  have := labelDepth_le s
  change 2 * labelDepth (.inr s) + 2 < _; omega

theorem keyEnc_dep : keyEnc t k = keyEnc t' k := by
  cases k <;> try rfl
  case wots w c =>
    have e : auth0CarryOf t.vals w = auth0CarryOf t'.vals w := by unfold auth0CarryOf; rw [node_dep h (Nat.le_add_right _ _)]
    dsimp only [keyEnc]; rw [e]

theorem keyLoc_dep (sk : SecretKey) : keyLoc sk t k = keyLoc sk t' k := by
  cases k with
  | prf c => rfl
  | msg m => rfl
  | mid s => dsimp only [keyLoc]; rw [query_dep h (s := s) (Nat.lt_succ_self _)]
  | last s =>
    dsimp only [keyLoc]
    rw [query_dep h (s := s) (by change _ < 2 * labelDepth (.inr s) + 2; omega), h (.mid s) (Nat.lt_succ_self _)]
  | wots w c =>
    have hc := c.isLt
    have e1 : msgPair t.vals w = msgPair t'.vals w := by unfold msgPair; rw [node_dep h (Nat.le_add_right _ _), node_dep h (Nat.le_add_right _ _)]
    have e2 : Reads w.l.val (t.raw w) c.val ↔ Reads w.l.val (t'.raw w) c.val :=
      and_congr_right fun _ => readsFrom_congr fun j hj => h (.wots w (ctrN j)) (by
        have : j % 2 ^ 24 ≤ j := Nat.mod_le _ _
        change 10000 + j % 2 ^ 24 < 10000 + c.val; omega)
    dsimp only [keyLoc]; rw [e1]; classical exact if_congr e2 rfl rfl
end

theorem queryTag_wotsQuery (w : WotsLeaf) (c : Nat) (lt rt : Node) : queryTag (wotsQuery w c lt rt) = TAG_H_WOTS := queryTag_wireHWots _ _ _ _ _ _

def keyTag : HKey → Nat
  | .prf _ => TAG_PRF
  | .msg _ => TAG_PRF_MSG
  | .mid _ | .last _ => TAG_CIRCUIT
  | .wots _ _ => TAG_H_WOTS

theorem queryTag_keyLoc {sk : SecretKey} {t : HTab} {k : HKey} {q : Query} (h : keyLoc sk t k = some q) : queryTag q = keyTag k := by
  cases k with
  | prf c => cases h; exact queryTag_prfQuery _ _
  | msg m => cases h; exact queryTag_wirePrfMsg _ _
  | mid s => dsimp only [keyLoc] at h; split_ifs at h; cases h; exact queryTag_siteQuery _ _
  | last s => dsimp only [keyLoc] at h; split_ifs at h <;> cases h; exacts [queryTag_siteQuery _ _, queryTag_siteRepQuery _ _ _]
  | wots w c => dsimp only [keyLoc] at h; split_ifs at h; cases h; exact queryTag_wotsQuery _ _ _ _

theorem canonicalQuery_inj {v : CircuitVals} {s s' : Site} (h : canonicalQuery v s = canonicalQuery v s') : s = s' :=
  (siteQuery_inj (by simp) (by simp) h).1

theorem keyLoc_inj (sk : SecretKey) (t : HTab) (k k' : HKey) (q : Query) (h : keyLoc sk t k = some q) (h' : keyLoc sk t k' = some q) : k = k' := by
  have ht := (queryTag_keyLoc h).symm.trans (queryTag_keyLoc h')
  cases k <;> cases k' <;> first | (dsimp only [keyTag] at ht; exact absurd ht (by decide)) | skip
  case prf.prf c c' => cases h; rw [(prfQuery_inj (Option.some.inj h')).2]
  case msg.msg m m' => cases h; rw [(wirePrfMsg_inj (Option.some.inj h')).2]
  case mid.mid s s' =>
    dsimp only [keyLoc] at h h'; split_ifs at h h'
    rw [canonicalQuery_inj (Option.some.inj (h.trans h'.symm))]
  case mid.last s s' =>
    dsimp only [keyLoc] at h h'; split_ifs at h h' with h1 h2
    · have := canonicalQuery_inj (Option.some.inj (h.trans h'.symm)); subst this; exact absurd h2 h1
    · exact absurd (Option.some.inj (h.trans h'.symm)) (siteQuery_ne_siteRepQuery _ _ _ _ _)
  case last.mid s' s =>
    dsimp only [keyLoc] at h h'; split_ifs at h h' with h1 h2
    · have := canonicalQuery_inj (Option.some.inj (h.trans h'.symm)); subst this; exact absurd h1 h2
    · exact absurd (Option.some.inj (h'.trans h.symm)) (siteQuery_ne_siteRepQuery _ _ _ _ _)
  case last.last s s' =>
    dsimp only [keyLoc] at h h'; split_ifs at h h' with h1 h2 h2
    · rw [canonicalQuery_inj (Option.some.inj (h.trans h'.symm))]
    · exact absurd (Option.some.inj (h.trans h'.symm)) (siteQuery_ne_siteRepQuery _ _ _ _ _)
    · exact absurd (Option.some.inj (h'.trans h.symm)) (siteQuery_ne_siteRepQuery _ _ _ _ _)
    · rw [(siteRepQuery_inj (Nat.pos_of_ne_zero h1) (Nat.pos_of_ne_zero h2) (Option.some.inj (h.trans h'.symm))).1]
  case wots.wots w c w' c' =>
    dsimp only [keyLoc] at h h'; split_ifs at h h'
    obtain ⟨rfl, e, -⟩ := wotsQuery_inj c.isLt c'.isLt (Option.some.inj (h.trans h'.symm))
    rw [Fin.ext e]

/-- Where the table goes. -/
noncomputable def plan (sk : SecretKey) : Gen.Plan HKey Query (BitVec 256) where
  rk := keyRk
  loc := keyLoc sk
  enc := keyEnc
  loc_dep _ _ _ h := keyLoc_dep h sk
  enc_dep _ _ _ h := keyEnc_dep h
  inj := keyLoc_inj sk

/-- **`base` with the honest answers `t` planted.** -/
noncomputable def planted (sk : SecretKey) (t : HTab) (base : Hash) : Hash := (plan sk).plant t base

/-! ### What the planted hash returns -/

section
variable (sk : SecretKey) (t : HTab) (base : Hash)

theorem planted_key {k : HKey} {q : Query} (h : keyLoc sk t k = some q) : planted sk t base q = keyEnc t k (t k) := (plan sk).plant_some h base
theorem planted_other {q : Query} (h : ∀ k, keyLoc sk t k ≠ some q) : planted sk t base q = base q := (plan sk).plant_none h base

theorem planted_prf (c : PrfCall) : planted sk t base (prfQuery (skSeedOf sk) c) = t (.prf c) := planted_key sk t base (k := .prf c) rfl
theorem planted_msg (m : Message) : planted sk t base (wirePrfMsg (skPrfOf sk) m) = t (.msg m) := planted_key sk t base (k := .msg m) rfl

theorem callAns_extra {s : Site} (h : siteExtra s ≠ 0) : callAns t.vals s 0 = t (.mid s) := if_neg (Ne.symm h)

theorem planted_site : SiteAgrees (planted sk t base) t.vals where
  site s := by
    by_cases h : siteExtra s = 0
    · rw [planted_key sk t base (k := .last s) (by dsimp only [keyLoc]; rw [if_pos h]), callAns_zero_of_single _ h]; rfl
    · rw [planted_key sk t base (k := .mid s) (by dsimp only [keyLoc]; rw [if_neg h]), callAns_extra t h]; rfl
  rep s i hi := by
    have h1 := siteExtra_le s
    have h : siteExtra s ≠ 0 := by omega
    obtain rfl : i = 0 := by omega
    have e : callAns t.vals s (0 + 1) = t (.last s) := by unfold callAns; rw [if_pos (by omega)]; rfl
    rw [callAns_extra t h, planted_key sk t base (k := .last s) (by dsimp only [keyLoc]; rw [if_neg h]), e]; rfl

/-- A counter that the signer asks for, at the honest pair. -/
theorem planted_wots {w : WotsLeaf} {c : Nat} (h : Reads w.l.val (t.raw w) c) :
    planted sk t base (wotsQuery w c (msgPair t.vals w).1 (msgPair t.vals w).2) = shiftAns w.l (auth0CarryOf t.vals w) (t.raw w c) := by
  have hc : c % 2 ^ 24 = c := Nat.mod_eq_of_lt (lt_of_lt_of_le h.1 (htMaxCtr_le24 _ w.l.isLt))
  refine planted_key sk t base (k := .wots w (ctrN c)) ?_
  dsimp only [keyLoc]
  rw [show (ctrN c).val = c from hc, if_pos h]

/-- Any other counter call is fresh. -/
theorem planted_wots_other {w : WotsLeaf} {c : Nat} {lt rt : Node} (hc : c < 2 ^ 24) (h : ¬ ((lt, rt) = msgPair t.vals w ∧ Reads w.l.val (t.raw w) c)) :
    planted sk t base (wotsQuery w c lt rt) = base (wotsQuery w c lt rt) := by
  refine planted_other sk t base fun k hk => ?_
  have ht := (queryTag_keyLoc hk).symm.trans (queryTag_wotsQuery _ _ _ _)
  cases k <;> first | (dsimp only [keyTag] at ht; exact absurd ht (by decide)) | skip
  case wots w' c' =>
    dsimp only [keyLoc] at hk; split_ifs at hk with hr
    obtain ⟨rfl, rfl, h1, h2⟩ := wotsQuery_inj c'.isLt hc (Option.some.inj hk)
    exact h ⟨Prod.ext h1.symm h2.symm, hr⟩

/-- A first call of a site on other inputs is fresh. -/
theorem planted_frame {q : Query} {s : Site} {xs : List Node} (hf : frame q = some (s, xs)) (h : xs ≠ (parents s).map (labelNode t.vals)) :
    planted sk t base q = base q := by
  obtain ⟨rfl, hl⟩ := siteQuery_of_frame hf
  refine planted_other sk t base fun k hk => ?_
  have ht := (queryTag_keyLoc hk).symm.trans (queryTag_siteQuery _ _)
  have key : ∀ s', canonicalQuery t.vals s' ≠ siteQuery s xs := fun s' e => by
    obtain ⟨rfl, e'⟩ := siteQuery_inj (by simp) (hl.trans (parents_length _)) e
    exact h e'.symm
  cases k <;> first | (dsimp only [keyTag] at ht; exact absurd ht (by decide)) | skip
  case mid s' => dsimp only [keyLoc] at hk; split_ifs at hk; exact key s' (Option.some.inj hk)
  case last s' =>
    dsimp only [keyLoc] at hk; split_ifs at hk
    exacts [key s' (Option.some.inj hk), siteQuery_ne_siteRepQuery _ _ _ _ _ (Option.some.inj hk).symm]

/-- A second call of a doubled node on another first answer is fresh. -/
theorem planted_rep {q : Query} {s : Site} {i : Nat} {x : BitVec 256} (hf : repFrame q = some (s, i, x)) (h : x ≠ callAns t.vals s i) :
    planted sk t base q = base q := by
  obtain ⟨rfl, hi⟩ := siteRepQuery_of_repFrame hf
  have h1 := siteExtra_le s
  obtain rfl : i = 0 := by omega
  rw [callAns_extra t (by omega)] at h
  refine planted_other sk t base fun k hk => ?_
  have ht := (queryTag_keyLoc hk).symm.trans (queryTag_siteRepQuery _ _ _)
  cases k <;> first | (dsimp only [keyTag] at ht; exact absurd ht (by decide)) | skip
  case mid s' => dsimp only [keyLoc] at hk; split_ifs at hk; exact siteQuery_ne_siteRepQuery _ _ _ _ _ (Option.some.inj hk)
  case last s' =>
    dsimp only [keyLoc] at hk; split_ifs at hk with h2
    · exact siteQuery_ne_siteRepQuery _ _ _ _ _ (Option.some.inj hk)
    · obtain ⟨rfl, -, e⟩ := siteRepQuery_inj (Nat.pos_of_ne_zero h2) hi (Option.some.inj hk)
      exact h e.symm

/-- Queries of no honest kind are fresh, among them all of `H_msg`, and PRF and salt calls with another key. -/
theorem planted_fresh {q : Query} (h1 : frame q = none) (h2 : repFrame q = none) (h3 : prfFrame (skSeedOf sk) q = none)
    (h4 : ∀ m, q ≠ wirePrfMsg (skPrfOf sk) m) (h5 : wotsFrame q = none) : planted sk t base q = base q := by
  refine planted_other sk t base fun k hk => ?_
  have key : ∀ s, canonicalQuery t.vals s ≠ q := fun s e => by rw [← e, frame_canonicalQuery] at h1; cases h1
  cases k with
  | prf c => cases hk; rw [prfFrame_prfQuery] at h3; cases h3
  | msg m => cases hk; exact h4 m rfl
  | mid s => dsimp only [keyLoc] at hk; split_ifs at hk; exact key s (Option.some.inj hk)
  | last s =>
    dsimp only [keyLoc] at hk; split_ifs at hk with h
    · exact key s (Option.some.inj hk)
    · cases hk; rw [repFrame_siteRepQuery _ _ _ (Nat.pos_of_ne_zero h)] at h2; cases h2
  | wots w c => dsimp only [keyLoc] at hk; split_ifs at hk; cases hk; rw [wotsFrame_wotsQuery] at h5; cases h5

theorem planted_hMsg (r : RVal) (m : Message) : planted sk t base (wireHMsg r m) = base (wireHMsg r m) := by
  refine planted_other sk t base fun k hk => ?_
  have ht := (queryTag_keyLoc hk).symm.trans (queryTag_wireHMsg _ _)
  cases k <;> (dsimp only [keyTag] at ht; exact absurd ht (by decide))

/-! ### What the signer computes -/

theorem planted_prfCoefs : (fun c => planted sk t base (prfQuery (skSeedOf sk) c)) = fun c => t (.prf c) := funext (planted_prf sk t base)

theorem planted_treeStarts (l : Fin 4) (tree : TreeN l.val) : TreeStarts (planted sk t base) (skSeedOf sk) t.vals l tree := fun lf ci => by
  rw [prfStarts_eq, planted_prfCoefs]; rfl
theorem planted_guardStarts (pos : PosN) : GuardStarts (planted sk t base) (skSeedOf sk) t.vals pos := fun o x =>
  (congrArg (fun a : BitVec 256 => a.extractLsb' (128 * (x.val % 2)) 128) (planted_prf sk t base (.guard pos o ⟨x.val / 2, by omega⟩))).symm

/-- The public key. -/
theorem eval_keygen_planted : evalWithAnswerFn (planted sk t base) (keygenIdeal sk) = pkRootOf (t (.last topRootSite)) :=
  eval_keygenIdeal (planted_site sk t base) sk (planted_treeStarts sk t base 3 _)

/-- **The signer's search depends on the counter table alone**: counter, word and failure do not depend on the circuit. -/
theorem eval_search_planted (w : WotsLeaf) : evalWithAnswerFn (planted sk t base)
    (searchSkipM (fun c => wireHWots w.l.val w.tree.val w.leaf.val c (msgPair t.vals w).1 (msgPair t.vals w).2)
      (decodeHWotsTarget w.l.val (auth0CarryOf t.vals w)) (skipOK w.l.val) (htMaxCtr w.l.val) 0 SKIP_K) = searchRaw w.l.val (t.raw w) := by
  rw [eval_searchSkipM]
  refine searchV_congr fun n hn hr => ?_
  rw [Nat.zero_add]
  exact (congrArg _ (planted_wots sk t base (w := w) ⟨hn, hr⟩)).trans (decode_shiftAns w.l (auth0CarryOf_lt _ _) _)
end

end ShrincsGolfCandidate.S2795.Red
